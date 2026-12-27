/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.NIZK.CRS
public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# The Naor–Yung double-encryption transform

The Naor–Yung transform [NaorYung1990] (1995 journal manuscript §3.3, printed pp. 12–13; §4,
Theorem 4.1, printed pp. 13–16) turns a public-key encryption scheme `E` secure against
chosen-plaintext attacks into one secure against non-adaptive chosen-ciphertext attacks, formulated
here with a multi-bit message space and an adaptive single-theorem NIZK system `N` as in
[Sahai1999] (MIT author PDF §4, construction on PDF p. 8, section PDF pp. 7–10). A public key holds
two independent public keys `pk₀, pk₁` of `E` and a reference string of `N`. Encryption encrypts the
message under both keys with independent coins and proves that the two ciphertexts encrypt the same
message. Decryption checks the proof and decrypts the first ciphertext with `sk₀`.

`cca1Experiment` is the non-adaptive chosen-ciphertext experiment of the scheme: the adversary
queries a decryption oracle, then chooses two messages, and guesses from the challenge without
further queries. `cca1On_advantage_le` is the concrete six-hop bound on its advantage, with no
factor in the number of decryption queries:

* zero knowledge replaces the reference string and the challenge proof by simulated ones;
* chosen-plaintext security of `E` under `pk₁` switches the second challenge ciphertext;
* the decryption oracle switches from `sk₀` to `sk₁`; the runs differ only after a query that
  verifies but decrypts differently under the two keys, and such a query is a false statement with
  an accepting proof, so this hop costs the reference-string indistinguishability and adaptive
  soundness advantages;
* chosen-plaintext security of `E` under `pk₀` switches the first challenge ciphertext;
* the oracle switches back, and zero knowledge restores the real proof.

The decryption-oracle switch uses the difference lemma
`Cslib.ProbOracleComp.IdenticalUntilBad.bind_apply_le` with a state that records the first bad
query, so its error is the probability that some query is bad, not a sum over queries.

## Main definitions

* `Cslib.Crypto.Protocols.NaorYung.PublicKey`, `Cslib.Crypto.Protocols.NaorYung.SecretKey`,
  `Cslib.Crypto.Protocols.NaorYung.Ciphertext`, `Cslib.Crypto.Protocols.NaorYung.Statement`,
  `Cslib.Crypto.Protocols.NaorYung.Witness`: domain records of the scheme.
* `Cslib.Crypto.Protocols.NaorYung.EqualRel`, `Cslib.Crypto.Protocols.NaorYung.decryptWith`,
  `Cslib.Crypto.Protocols.NaorYung.scheme`: the Naor–Yung relation, decryption helper, and scheme.
* `Cslib.Crypto.Protocols.NaorYung.Adversary`, `Cslib.Crypto.Protocols.NaorYung.validBoth`,
  `Cslib.Crypto.Protocols.NaorYung.cca1Experiment`,
  `Cslib.Crypto.Protocols.NaorYung.cca1Advantage`: the non-adaptive chosen-ciphertext experiment.
* `Cslib.Crypto.Protocols.NaorYung.ZKState`, `Cslib.Crypto.Protocols.NaorYung.CPAState`,
  `Cslib.Crypto.Protocols.NaorYung.zkAdversary`, `Cslib.Crypto.Protocols.NaorYung.cpaAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.badQuery`, `Cslib.Crypto.Protocols.NaorYung.recordingOracle`,
  `Cslib.Crypto.Protocols.NaorYung.soundnessAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.crsDistinguisher`: the reductions and their saved states.

## Main results

* `Cslib.Crypto.Protocols.NaorYung.scheme_correct`: correctness from perfect correctness of `E`
  on valid messages and supported coins, and perfect completeness of `N`.
* `Cslib.Crypto.Protocols.NaorYung.cca1On_advantage_le`: the concrete six-hop advantage bound.

## References

* [M. Naor and M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990] (STOC '90; 1995 journal manuscript §3.3, printed pp. 12–13, and §4,
  Theorem 4.1, printed pp. 13–16).
* [A. Sahai, *Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext
  security*][Sahai1999] (FOCS '99; MIT author PDF §4, construction on PDF p. 8, section PDF
  pp. 7–10).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.NaorYung

open Probability
open scoped NNReal ENNReal

variable {PK SK M R C CRS Trap Pi σ : Type}

/-- Public key of the Naor–Yung scheme: two component public keys and a NIZK reference string. -/
structure PublicKey (PK CRS : Type) where
  /-- First component public key. -/
  pk₀ : PK
  /-- Second component public key. -/
  pk₁ : PK
  /-- NIZK common reference string. -/
  crs : CRS

/-- Secret key of the Naor–Yung scheme: the first decryption key together with the public key
components needed to verify proofs during decryption. -/
structure SecretKey (SK PK CRS : Type) where
  /-- Component decryption key (`sk₀` in `scheme`, or `sk₁` in `decryptWith` with `useSecond`). -/
  sk : SK
  /-- First component public key. -/
  pk₀ : PK
  /-- Second component public key. -/
  pk₁ : PK
  /-- NIZK common reference string. -/
  crs : CRS

/-- Ciphertext of the Naor–Yung scheme: two component ciphertexts and a consistency proof. -/
structure Ciphertext (C Pi : Type) where
  /-- Ciphertext under `pk₀`. -/
  ct₀ : C
  /-- Ciphertext under `pk₁`. -/
  ct₁ : C
  /-- Proof of plaintext equality. -/
  proof : Pi

/-- Statement for the Naor–Yung equal-plaintext relation: the two public keys and two
ciphertexts. -/
structure Statement (PK C : Type) where
  /-- First component public key. -/
  pk₀ : PK
  /-- Second component public key. -/
  pk₁ : PK
  /-- Ciphertext under `pk₀`. -/
  ct₀ : C
  /-- Ciphertext under `pk₁`. -/
  ct₁ : C

/-- Witness for the Naor–Yung equal-plaintext relation: a message and both encryption coins. -/
structure Witness (M R : Type) where
  /-- Plaintext message. -/
  msg : M
  /-- Coins for the first encryption. -/
  coin₀ : R
  /-- Coins for the second encryption. -/
  coin₁ : R

/-- Saved state passed between stages of `zkAdversary`. -/
structure ZKState (σ C : Type) where
  /-- Whether the chosen message pair is admissible under both keys. -/
  admissible : Bool
  /-- Saved first-stage adversary state. -/
  advState : σ
  /-- First challenge ciphertext. -/
  ct₀ : C
  /-- Second challenge ciphertext. -/
  ct₁ : C

/-- Saved state passed between stages of `cpaAdversary`. -/
structure CPAState (σ PK CRS Trap C : Type) where
  /-- Whether the chosen message pair is admissible under the locally generated key. -/
  admissible : Bool
  /-- Saved first-stage adversary state. -/
  advState : σ
  /-- Full Naor–Yung public key given to the adversary. -/
  pk : PublicKey PK CRS
  /-- Simulation trapdoor for the reference string. -/
  trap : Trap
  /-- Challenge ciphertext generated under the locally generated key. -/
  otherCt : C

/-- The equal-plaintext relation for valid messages `validMsg`: `w` witnesses that `x` encrypts
the valid message `w.msg` under `(x.pk₀, x.pk₁)` with supported coins `w.coin₀` and `w.coin₁`. -/
def EqualRel (E : ExplicitCoinPKE PK SK M R C) (validMsg : M → Prop)
    (w : Witness M R) (x : Statement PK C) : Prop :=
  validMsg w.msg ∧
    w.coin₀ ∈ (ProbComp.eval E.sampleCoins).support ∧
    w.coin₁ ∈ (ProbComp.eval E.sampleCoins).support ∧
    x.ct₀ = E.encDet x.pk₀ w.msg w.coin₀ ∧
    x.ct₁ = E.encDet x.pk₁ w.msg w.coin₁

/-- Decryption with `sk`: check the proof against `(sk.pk₀, sk.pk₁, ct.ct₀, ct.ct₁)`, then
decrypt `ct.ct₀` (or `ct.ct₁` if `useSecond`) with `sk.sk`. -/
def decryptWith (E : ExplicitCoinPKE PK SK M R C)
    (N : CRSNIZK CRS Trap (Statement PK C) (Witness M R) Pi) (useSecond : Bool)
    (sk : SecretKey SK PK CRS) (ct : Ciphertext C Pi) : Option M :=
  if N.verify sk.crs ⟨sk.pk₀, sk.pk₁, ct.ct₀, ct.ct₁⟩ ct.proof then
    E.dec sk.sk (if useSecond then ct.ct₁ else ct.ct₀)
  else none

/-- The Naor–Yung scheme [NaorYung1990] (1995 journal manuscript §3.3, printed pp. 12–13;
multi-bit version as in [Sahai1999] MIT author PDF §4, PDF p. 8): two key pairs of `E` and an
honest reference string of `N`; encryption under both public keys with a proof of plaintext
equality; decryption with `sk₀` after checking the proof. -/
def scheme (E : ExplicitCoinPKE PK SK M R C)
    (N : CRSNIZK CRS Trap (Statement PK C) (Witness M R) Pi) :
    PKE (PublicKey PK CRS) (SecretKey SK PK CRS) M (Ciphertext C Pi) where
  keyGen := do
    let k₀ ← E.keyGen
    let k₁ ← E.keyGen
    let crs ← N.setup
    return (⟨k₀.1, k₁.1, crs⟩, ⟨k₀.2, k₀.1, k₁.1, crs⟩)
  encrypt pk m := do
    let r₀ ← E.sampleCoins
    let r₁ ← E.sampleCoins
    let c₀ := E.encDet pk.pk₀ m r₀
    let c₁ := E.encDet pk.pk₁ m r₁
    let π ← N.prove pk.crs ⟨pk.pk₀, pk.pk₁, c₀, c₁⟩ ⟨m, r₀, r₁⟩
    return ⟨c₀, c₁, π⟩
  decrypt := decryptWith E N false

/-- **Correctness of the Naor–Yung scheme**: if `E` decrypts every encryption of a message
satisfying `validMsg` with supported coins under a generated key pair, and `N` is perfectly
complete for `EqualRel E validMsg`, then `(scheme E N)` recovers every message satisfying
`validMsg`. -/
theorem scheme_correct (E : ExplicitCoinPKE PK SK M R C)
    (N : CRSNIZK CRS Trap (Statement PK C) (Witness M R) Pi) (validMsg : M → Prop)
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m, validMsg m →
      ∀ r ∈ (ProbComp.eval E.sampleCoins).support, E.dec keys.2 (E.encDet keys.1 m r) = some m)
    (hN : N.Complete (EqualRel E validMsg)) :
    ∀ keys ∈ (ProbComp.eval (scheme E N).keyGen).support, ∀ m, validMsg m →
      ∀ ct ∈ (ProbComp.eval ((scheme E N).encrypt keys.1 m)).support,
        (scheme E N).decrypt keys.2 ct = some m := by
  intro keys hkeys m hm ct hct
  simp only [scheme] at hkeys hct
  supp_cases hkeys with ⟨k₀, hk₀, k₁, -, crs, hcrs, rfl⟩
  supp_cases hct with ⟨r₀, hr₀, r₁, hr₁, π, hπ, rfl⟩
  simp only [scheme, decryptWith, hN crs hcrs _ _ ⟨hm, hr₀, hr₁, rfl, rfl⟩ π hπ, ↓reduceIte,
    Bool.false_eq_true]
  exact hE k₀ hk₀ m hm r₀ hr₀

/-- A non-adaptive chosen-ciphertext adversary against `scheme E N`: it chooses a message pair and
a state with access to a decryption oracle, then guesses from the challenge with no oracle. -/
structure Adversary (PK C CRS Pi M σ : Type) where
  /-- Receive the public key and choose a message pair and a state, querying decryption. -/
  choose : PublicKey PK CRS → ProbOracleComp (fun _ : Ciphertext C Pi => Option M)
    (MessagePair M × σ)
  /-- Receive the state and the challenge ciphertext and output a guess. -/
  guess : σ → Ciphertext C Pi → ProbComp Bool

/-- A message pair is admissible for the Naor–Yung public key when it is admissible for both
component public keys. -/
def validBoth (valid : PK → M → M → Bool) (pk : PublicKey PK CRS) (pair : MessagePair M) : Bool :=
  valid pk.pk₀ pair.msg₀ pair.msg₁ && valid pk.pk₁ pair.msg₀ pair.msg₁

section Experiments

variable (valid : PK → M → M → Bool) (E : ExplicitCoinPKE PK SK M R C)
  (N : CRSNIZK CRS Trap (Statement PK C) (Witness M R) Pi) (A : Adversary PK C CRS Pi M σ)

/-- The non-adaptive chosen-ciphertext experiment of `scheme E N` with admissibility predicate
`valid`: the adversary queries the decryption oracle, chooses a pair, and on an admissible pair
guesses from an encryption of the message selected by `b`. -/
def cca1Experiment (b : Bool) : Experiment := do
  let keys ← (scheme E N).keyGen
  let choice ← ProbOracleComp.run (A.choose keys.1) fun ct =>
    pure ((scheme E N).decrypt keys.2 ct)
  if validBoth valid keys.1 choice.1 then
    let ct ← (scheme E N).encrypt keys.1 (choice.1.select b)
    A.guess choice.2 ct
  else
    return false

/-- The non-adaptive chosen-ciphertext advantage of `A` against `scheme E N`. -/
noncomputable def cca1Advantage : ℝ≥0 :=
  Experiment.advantage (cca1Experiment valid E N A false) (cca1Experiment valid E N A true)

/-- The zero-knowledge distinguisher of the first and last hops: it plays the experiment with the
given reference string up to the challenge, submits the challenge statement and witness (falling
back to `mDefault` when the chosen pair is inadmissible), and finishes the experiment with the
received proof. -/
def zkAdversary (mDefault : M) (b : Bool) :
    TwoStage CRS (Statement PK C × Witness M R) Pi Bool (ZKState σ C) where
  choose crs := do
    let k₀ ← E.keyGen
    let k₁ ← E.keyGen
    let pk : PublicKey PK CRS := ⟨k₀.1, k₁.1, crs⟩
    let choice ← ProbOracleComp.run (A.choose pk) fun ct =>
      pure (decryptWith E N false ⟨k₀.2, k₀.1, k₁.1, crs⟩ ct)
    let r₀ ← E.sampleCoins
    let r₁ ← E.sampleCoins
    let ok := validBoth valid pk choice.1
    let m := if ok then choice.1.select b else mDefault
    let c₀ := E.encDet k₀.1 m r₀
    let c₁ := E.encDet k₁.1 m r₁
    return ((⟨k₀.1, k₁.1, c₀, c₁⟩, ⟨m, r₀, r₁⟩), ⟨ok, choice.2, c₀, c₁⟩)
  guess st π := if st.admissible then A.guess st.advState ⟨st.ct₀, st.ct₁, π⟩ else return false

/-- The chosen-plaintext adversary against `E`: with `useFirst = false` the challenge key plays
`pk₁` and the decryption oracle uses `sk₀`; with `useFirst = true` it plays `pk₀` and the oracle
uses `sk₁`. It generates the other key pair and a simulated reference string itself. -/
def cpaAdversary (useFirst : Bool) :
    TwoStage PK (MessagePair M) C Bool (CPAState σ PK CRS Trap C) where
  choose pkc := do
    let ko ← E.keyGen
    let (crs, trap) ← N.simSetup
    let pk : PublicKey PK CRS := if useFirst then ⟨pkc, ko.1, crs⟩ else ⟨ko.1, pkc, crs⟩
    let choice ← ProbOracleComp.run (A.choose pk) fun c =>
      pure (decryptWith E N useFirst ⟨ko.2, pk.pk₀, pk.pk₁, crs⟩ c)
    let ro ← E.sampleCoins
    return (choice.1, ⟨valid ko.1 choice.1.msg₀ choice.1.msg₁, choice.2, pk, trap,
      E.encDet ko.1 (choice.1.select useFirst) ro⟩)
  guess st cc := do
    let c₀ := if useFirst then cc else st.otherCt
    let c₁ := if useFirst then st.otherCt else cc
    if st.admissible then
      let π ← N.simProve st.pk.crs st.trap ⟨st.pk.pk₀, st.pk.pk₁, c₀, c₁⟩
      A.guess st.advState ⟨c₀, c₁, π⟩
    else
      return false

/-- A decryption query is bad when its proof verifies but the two ciphertexts decrypt differently
under `sk₀` and `sk₁`. -/
def badQuery [DecidableEq M] (k₀ k₁ : PK × SK) (crs : CRS) (ct : Ciphertext C Pi) : Bool :=
  N.verify crs ⟨k₀.1, k₁.1, ct.ct₀, ct.ct₁⟩ ct.proof &&
    decide (E.dec k₀.2 ct.ct₀ ≠ E.dec k₁.2 ct.ct₁)

/-- The decryption oracle with `sk₀` that also records the first bad query. -/
def recordingOracle [DecidableEq M] (k₀ k₁ : PK × SK) (crs : CRS) (ct : Ciphertext C Pi) :
    StateT (Option (Ciphertext C Pi)) ProbComp (Option M) := fun s =>
  pure (decryptWith E N false ⟨k₀.2, k₀.1, k₁.1, crs⟩ ct,
    s.or (if badQuery E N k₀ k₁ crs ct then some ct else none))

/-- The soundness adversary: given a reference string, it generates both key pairs, runs the
adversary's first stage with the `sk₀` oracle, and outputs the statement and proof of the first bad
query, if any. -/
def soundnessAdversary [DecidableEq M] (crs : CRS) : ProbComp (Option (Statement PK C × Pi)) :=
  do
  let k₀ ← E.keyGen
  let k₁ ← E.keyGen
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (recordingOracle E N k₀ k₁ crs)) (A.choose ⟨k₀.1, k₁.1, crs⟩)).run none
  return out.2.map fun ct => (⟨k₀.1, k₁.1, ct.ct₀, ct.ct₁⟩, ct.proof)

/-- The reference-string distinguisher: whether the soundness adversary finds a bad query. -/
def crsDistinguisher [DecidableEq M] (crs : CRS) : Experiment :=
  Option.isSome <$> soundnessAdversary E N A crs

end Experiments

/-! ### Deterministic oracles that agree until a bad query -/

section UntilBad

variable {Q Ans α : Type}

/-- Two deterministic oracles that agree on every query that is not bad give runs whose
continuations differ by at most the probability that the first run makes a bad query. -/
private theorem eval_run_bind_le (o₁ o₂ : Q → Ans) (isBad : Q → Bool)
    (hagree : ∀ q, isBad q = false → o₁ q = o₂ q)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) (next : α → Game) :
    (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₁ q))).bind next true ≤
        (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₂ q))).bind next true +
          ((ProbOracleComp.runWith
            (OracleComp.latchHandler (fun q => PMF.pure (o₁ q)) fun q _ => isBad q)
            prog false).map Prod.snd) true ∧
      (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₂ q))).bind next true ≤
        (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₁ q))).bind next true +
          ((ProbOracleComp.runWith
            (OracleComp.latchHandler (fun q => PMF.pure (o₁ q)) fun q _ => isBad q)
            prog false).map Prod.snd) true := by
  have hiub := ProbOracleComp.identicalUntilBad_latchHandler
    (fun q => PMF.pure (o₁ q)) (fun q => PMF.pure (o₂ q)) (fun q _ => isBad q)
    fun q _ hq => by rw [hagree q hq]
  have h₁ := hiub.bind_apply_le prog false (fun x => next x.1) true
  have h₂ := hiub.symm.bind_apply_le prog false (fun x => next x.1) true
  rw [← hiub.bad_eq] at h₂
  rw [← Cslib.Probability.PMF.map_apply_eq_toOuterMeasure] at h₁ h₂
  have hfst (o : Q → Ans) :
      ProbComp.eval (ProbOracleComp.run prog fun q => pure (o q)) =
        (ProbOracleComp.runWith
          (OracleComp.latchHandler (fun q => PMF.pure (o q)) fun q _ => isBad q)
          prog false).map Prod.fst :=
    (ProbOracleComp.interpret_pure_eq_eval_run prog o).symm.trans
      (ProbOracleComp.runWith_latchHandler_map_fst _ _ prog false).symm
  simp only [hfst, PMF.bind_map, Function.comp_def]
  exact ⟨h₁, h₂⟩

end UntilBad

/-! ### The six hops -/

section Security

variable (valid : PK → M → M → Bool) (E : ExplicitCoinPKE PK SK M R C)
  (N : CRSNIZK CRS Trap (Statement PK C) (Witness M R) Pi) (A : Adversary PK C CRS Pi M σ)

/-- Sampled keys and simulated setup bundled for the oracle-switching step. -/
private structure SwitchState (PK SK CRS Trap : Type) where
  k₀ : PK × SK
  k₁ : PK × SK
  crs : CRS
  trap : Trap

/-- The hybrid experiments: a simulated reference string and proof, the decryption oracle with
`sk₀` or (`useSecond`) `sk₁`, and the challenge ciphertexts encrypting the messages selected by
`b₀` and `b₁`. -/
private def hybrid (useSecond b₀ b₁ : Bool) : Experiment := do
  let k₀ ← E.keyGen
  let k₁ ← E.keyGen
  let (crs, trap) ← N.simSetup
  let pk : PublicKey PK CRS := ⟨k₀.1, k₁.1, crs⟩
  let choice ← ProbOracleComp.run (A.choose pk) fun c =>
    pure (decryptWith E N useSecond ⟨if useSecond then k₁.2 else k₀.2, k₀.1, k₁.1, crs⟩ c)
  if validBoth valid pk choice.1 then
    let r₀ ← E.sampleCoins
    let r₁ ← E.sampleCoins
    let c₀ := E.encDet k₀.1 (choice.1.select b₀) r₀
    let c₁ := E.encDet k₁.1 (choice.1.select b₁) r₁
    let π ← N.simProve crs trap ⟨k₀.1, k₁.1, c₀, c₁⟩
    A.guess choice.2 ⟨c₀, c₁, π⟩
  else
    return false

private theorem eval_cca1Experiment_eq_zkReal (mDefault : M) (b : Bool) :
    ProbComp.eval (cca1Experiment valid E N A b) =
      ProbComp.eval (N.zkRealExperiment (zkAdversary valid E N A mDefault b)) := by
  simp only [cca1Experiment, CRSNIZK.zkRealExperiment, zkAdversary, scheme, pmf_norm]
  peel_binds k₀ k₁ crs choice
  cases validBoth valid ⟨k₀.1, k₁.1, crs⟩ choice.1 <;>
    simp [pmf_norm, PMF.bind_const]

private theorem eval_hybrid_eq_zkSim (mDefault : M) (b : Bool) :
    ProbComp.eval (hybrid valid E N A false b b) =
      ProbComp.eval (N.zkSimExperiment (zkAdversary valid E N A mDefault b)) := by
  simp only [hybrid, CRSNIZK.zkSimExperiment, zkAdversary, Bool.false_eq_true, ↓reduceIte,
    pmf_norm]
  peel_binds k₀ k₁ ct choice
  cases validBoth valid ⟨k₀.1, k₁.1, ct.1⟩ choice.1 <;>
    simp [pmf_norm, PMF.bind_const]

private theorem eval_hybrid_eq_cpa (useFirst b : Bool) :
    ProbComp.eval (hybrid valid E N A useFirst (if useFirst then b else false)
        (if useFirst then true else b)) =
      ProbComp.eval (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A useFirst) b) := by
  cases useFirst
  · simp only [hybrid, PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE,
      ExplicitCoinPKE.encrypt, cpaAdversary, ↓reduceIte, Bool.false_eq_true, pmf_norm]
    rw [PMF.bind_comm E.keyGen.eval E.keyGen.eval]
    peel_binds k₁ k₀ ct choice
    rcases Bool.eq_false_or_eq_true (valid k₀.1 choice.1.msg₀ choice.1.msg₁) with h₀ | h₀ <;>
      rcases Bool.eq_false_or_eq_true (valid k₁.1 choice.1.msg₀ choice.1.msg₁) with h₁ | h₁ <;>
      simp [validBoth, h₀, h₁, pmf_norm, PMF.bind_const, show (fun _ : R => false) =
        Function.const R false from rfl]
  · simp only [hybrid, PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE,
      ExplicitCoinPKE.encrypt, cpaAdversary, ↓reduceIte, pmf_norm]
    peel_binds k₀ k₁ ct choice
    rcases Bool.eq_false_or_eq_true (valid k₀.1 choice.1.msg₀ choice.1.msg₁) with h₀ | h₀ <;>
      rcases Bool.eq_false_or_eq_true (valid k₁.1 choice.1.msg₀ choice.1.msg₁) with h₁ | h₁ <;>
      simp only [validBoth, h₀, h₁, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        pmf_norm, PMF.bind_const]
    rw [PMF.bind_comm E.sampleCoins.eval E.sampleCoins.eval]

private theorem eval_soundnessExperiment_eq [DecidableEq M] (validMsg : M → Prop)
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m, validMsg m →
      ∀ r ∈ (ProbComp.eval E.sampleCoins).support, E.dec keys.2 (E.encDet keys.1 m r) = some m) :
    ProbComp.eval (N.soundnessExperiment (EqualRel E validMsg) (soundnessAdversary E N A)) =
      ProbComp.eval (N.setup >>= crsDistinguisher E N A) := by
  classical
  simp only [CRSNIZK.soundnessExperiment, crsDistinguisher, soundnessAdversary, pmf_norm,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  peel_binds crs k₀ k₁ y
  have hh : (fun q state => ProbComp.eval (recordingOracle E N k₀ k₁ crs q state)) =
      OracleComp.firstHitHandler
        (fun c => PMF.pure (decryptWith E N false ⟨k₀.2, k₀.1, k₁.1, crs⟩ c))
        (fun c _ => if badQuery E N k₀ k₁ crs c then some c else none) :=
    funext₂ fun q state => by simp [recordingOracle, OracleComp.firstHitHandler_apply, pmf_norm]
  rw [hh] at y_mem
  rcases y with ⟨_, _ | ct⟩
  · simp [pmf_norm]
  · obtain ⟨q, -, -, hhit⟩ := ProbOracleComp.exists_of_mem_support_runWith_firstHitHandler y_mem
    cases hbad : badQuery E N k₀ k₁ crs q <;>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hhit
    subst hhit
    simp only [badQuery, Bool.and_eq_true, decide_eq_true_eq] at hbad
    simp only [pmf_norm, Option.map_some, Option.isSome_some, hbad.1, Bool.true_and]
    congr 2
    simp only [decide_eq_true_eq]
    rintro ⟨⟨m, r₀, r₁⟩, hm, hr₀, hr₁, h₀, h₁⟩
    dsimp only at h₀ h₁
    exact hbad.2 (by rw [h₀, h₁, hE k₀ k₀_mem m hm r₀ hr₀, hE k₁ k₁_mem m hm r₁ hr₁])

private theorem advantage_hybrid_switch [DecidableEq M] (validMsg : M → Prop)
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m, validMsg m →
      ∀ r ∈ (ProbComp.eval E.sampleCoins).support, E.dec keys.2 (E.encDet keys.1 m r) = some m)
    (b₀ b₁ : Bool) :
    Experiment.advantage (hybrid valid E N A false b₀ b₁) (hybrid valid E N A true b₀ b₁) ≤
      N.crsAdvantage (crsDistinguisher E N A) +
        Experiment.succProbability
          (N.soundnessExperiment (EqualRel E validMsg) (soundnessAdversary E N A)) := by
  let μ : PMF (SwitchState PK SK CRS Trap) := (ProbComp.eval E.keyGen).bind fun k₀ =>
    (ProbComp.eval E.keyGen).bind fun k₁ =>
      (ProbComp.eval N.simSetup).bind fun ct => PMF.pure ⟨k₀, k₁, ct.1, ct.2⟩
  let oracle (u : Bool) (x : SwitchState PK SK CRS Trap) (c : Ciphertext C Pi) : Option M :=
    decryptWith E N u ⟨if u then x.k₁.2 else x.k₀.2, x.k₀.1, x.k₁.1, x.crs⟩ c
  let next (x : SwitchState PK SK CRS Trap) (choice : MessagePair M × σ) : Game :=
    ProbComp.eval (if validBoth valid ⟨x.k₀.1, x.k₁.1, x.crs⟩ choice.1 then do
      let r₀ ← E.sampleCoins; let r₁ ← E.sampleCoins
      let c₀ := E.encDet x.k₀.1 (choice.1.select b₀) r₀
      let c₁ := E.encDet x.k₁.1 (choice.1.select b₁) r₁
      let π ← N.simProve x.crs x.trap ⟨x.k₀.1, x.k₁.1, c₀, c₁⟩
      A.guess choice.2 ⟨c₀, c₁, π⟩ else return false)
  have hG : ∀ u, ProbComp.eval (hybrid valid E N A u b₀ b₁) = μ.bind fun x => (ProbComp.eval
      (ProbOracleComp.run (A.choose ⟨x.k₀.1, x.k₁.1, x.crs⟩) fun c => pure (oracle u x c))).bind
      (next x) := fun u => by simp [hybrid, μ, oracle, next, pmf_norm]
  rw [Experiment.advantage, hG false, hG true]
  refine (Game.advantage_bind_le_succProbability_bind μ _ _ _ fun x =>
    eval_run_bind_le (oracle false x) (oracle true x) (badQuery E N x.k₀ x.k₁ x.crs)
      (fun q hq => by
        simp only [badQuery, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hq
        simp only [oracle, decryptWith]
        rcases hq with h | h <;> simp [h])
      (A.choose ⟨x.k₀.1, x.k₁.1, x.crs⟩) (next x)).trans ?_
  have hErr : μ.bind (fun x =>
      (ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (oracle false x q))
          fun q _ => badQuery E N x.k₀ x.k₁ x.crs q)
        (A.choose ⟨x.k₀.1, x.k₁.1, x.crs⟩) false).map Prod.snd) =
      ProbComp.eval ((Prod.fst <$> N.simSetup) >>= crsDistinguisher E N A) := by
    simp only [μ, crsDistinguisher, soundnessAdversary, pmf_norm,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    peel_binds k₀ k₁ ct
    have hh : (fun q state => ProbComp.eval (recordingOracle E N k₀ k₁ ct.1 q state)) =
        OracleComp.firstHitHandler (fun q => PMF.pure (oracle false ⟨k₀, k₁, ct.1, ct.2⟩ q))
          (fun q _ => if badQuery E N k₀ k₁ ct.1 q then some q else none) :=
      funext₂ fun q state => by
        simp [recordingOracle, OracleComp.firstHitHandler_apply, oracle, pmf_norm]
    have his := ProbOracleComp.runWith_firstHitHandler_map_isSome
      (fun q => PMF.pure (oracle false ⟨k₀, k₁, ct.1, ct.2⟩ q))
      (fun q _ => if badQuery E N k₀ k₁ ct.1 q then some q else none)
      (A.choose ⟨k₀.1, k₁.1, ct.1⟩) none
    have hpred : (fun (q : Ciphertext C Pi) (_ : Option M) =>
        (if badQuery E N k₀ k₁ ct.1 q then some q else none).isSome) =
        fun q _ => badQuery E N k₀ k₁ ct.1 q :=
      funext₂ fun q _ => by cases badQuery E N k₀ k₁ ct.1 q <;> rfl
    rw [hpred, Option.isSome_none] at his
    simp only [hh, ← his, PMF.map, pmf_norm, Option.isSome_map, Prod.map_snd]
  rw [hErr, Experiment.succProbability, eval_soundnessExperiment_eq E N A validMsg hE]
  have hcrs : Game.advantage (ProbComp.eval ((Prod.fst <$> N.simSetup) >>= crsDistinguisher E N A))
      (ProbComp.eval (N.setup >>= crsDistinguisher E N A)) ≤
      N.crsAdvantage (crsDistinguisher E N A) := (Game.advantage_comm _ _).le
  game_trans using [hcrs]

/-- **Concrete six-hop CCA1 advantage bound** for `scheme E N`, the per-instance bound behind
`NaorYung.word_indcca1On`: for every admissibility predicate `valid` and valid-message predicate
`validMsg`, the advantage of `A` is at most two zero-knowledge advantages, two chosen-plaintext
advantages against `E`, and twice the sum of the reference-string indistinguishability and
adaptive soundness advantages, with no factor in the number of decryption queries. -/
theorem cca1On_advantage_le [DecidableEq M] (validMsg : M → Prop) (mDefault : M)
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m, validMsg m →
      ∀ r ∈ (ProbComp.eval E.sampleCoins).support, E.dec keys.2 (E.encDet keys.1 m r) = some m) :
    cca1Advantage valid E N A ≤
      N.zkAdvantage (zkAdversary valid E N A mDefault false) +
      Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) false)
        (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) true) +
      2 * (N.crsAdvantage (crsDistinguisher E N A) +
        Experiment.succProbability
          (N.soundnessExperiment (EqualRel E validMsg) (soundnessAdversary E N A))) +
      Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) false)
        (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) true) +
      N.zkAdvantage (zkAdversary valid E N A mDefault true) := by
  have h23 := advantage_hybrid_switch valid E N A validMsg hE false true
  have h45 := (Game.advantage_comm _ _).trans_le
    (advantage_hybrid_switch valid E N A validMsg hE true true)
  have h01 : Game.advantage (ProbComp.eval (cca1Experiment valid E N A false))
      (ProbComp.eval (hybrid valid E N A false false false)) =
        N.zkAdvantage (zkAdversary valid E N A mDefault false) := by
    rw [eval_cca1Experiment_eq_zkReal valid E N A mDefault,
      eval_hybrid_eq_zkSim valid E N A mDefault]
    rfl
  have hcpa : ∀ u, Game.advantage
      (ProbComp.eval (hybrid valid E N A u (if u then false else false)
        (if u then true else false)))
      (ProbComp.eval (hybrid valid E N A u (if u then true else false)
        (if u then true else true))) =
        Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A u) false)
          (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A u) true) := fun u => by
    rw [eval_hybrid_eq_cpa valid E N A u false, eval_hybrid_eq_cpa valid E N A u true]
  have h12 := by simpa using hcpa false
  have h34 := by simpa using hcpa true
  have h56 : Game.advantage (ProbComp.eval (hybrid valid E N A false true true))
      (ProbComp.eval (cca1Experiment valid E N A true)) =
        N.zkAdvantage (zkAdversary valid E N A mDefault true) := by
    rw [Game.advantage_comm, eval_cca1Experiment_eq_zkReal valid E N A mDefault,
      eval_hybrid_eq_zkSim valid E N A mDefault]
    rfl
  change Game.advantage (ProbComp.eval (cca1Experiment valid E N A false))
    (ProbComp.eval (cca1Experiment valid E N A true)) ≤ _
  game_trans [ProbComp.eval (hybrid valid E N A false false false),
    ProbComp.eval (hybrid valid E N A false false true),
    ProbComp.eval (hybrid valid E N A true false true),
    ProbComp.eval (hybrid valid E N A true true true),
    ProbComp.eval (hybrid valid E N A false true true)]
    using [h01.le, h12.le, h23, h34.le, h45, h56.le]

end Security

end Cslib.Crypto.Protocols.NaorYung
