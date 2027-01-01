/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Symmetric KDF-Chain (Key Ratchet) Definitions

This module defines a domain-separated salted random-oracle symmetric KDF-chain (forward-secure
key ratchet) over a random oracle `H : Salt x ((K x AD) + (K x AD)) -> K`. Starting from a uniform
initial chain key `c_0 : K`, public salt `a : Salt`, and public associated-data sequence
`ad : Fin L -> AD`, step `i : Fin L` derives:

* next chain key `c_{i+1} = H (a, Sum.inl (c_i, ad i))`,
* session key `k_i = H (a, Sum.inr (c_i, ad i))`.

The real experiment outputs `(a, (k_0, ..., k_{L-1}), c_L)` (exposing the final chain key `c_L`
after `L` steps to model post-ratchet state compromise), while the ideal experiment outputs
`(a, (u_0, ..., u_{L-1}), u_L)` with independent uniform keys in `K`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRatchet.RatchetDomain`: domain-separated salted oracle domain
  `Salt x ((K x AD) + (K x AD))`.
* `Cslib.Crypto.AIROM.SaltedRatchet.ratchetEval`,
  `Cslib.Crypto.AIROM.SaltedRatchet.ratchetChainKey`: pure evaluation of the `L`-step KDF-chain
  and its intermediate chain-key sequence.
* `Cslib.Crypto.AIROM.SaltedRatchet.ratchetEvalM`: `2 * L`-query oracle evaluation of the ratchet.
* `Cslib.Crypto.AIROM.SaltedRatchet.ratchetRealExp`,
  `Cslib.Crypto.AIROM.SaltedRatchet.ratchetIdealExp`: real and ideal forward-secure key-ratchet
  experiments.
* `Cslib.Crypto.AIROM.SaltedRatchet.ratchetRealGame`,
  `Cslib.Crypto.AIROM.SaltedRatchet.ratchetIdealGame`: the corresponding `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedRatchet.ratchetEval_fst_eq`,
  `Cslib.Crypto.AIROM.SaltedRatchet.ratchetEval_snd_eq`: pointwise agreement of `ratchetEval`
  with the chain-key recurrence `ratchetChainKey`.
* `Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_ratchetEvalM`,
  `Cslib.Crypto.AIROM.SaltedRatchet.run_ratchetEvalM`: `ratchetEvalM` makes at most `2 * L`
  oracle queries and matches `ratchetEval` against every fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_ratchetRealExp`,
  `Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_ratchetIdealExp`: both experiments lift a
  `T`-query distinguisher to a `(2 * L + T)`-query program.
* `Cslib.Crypto.AIROM.SaltedRatchet.ratchet_advantage_eq_zero_of_steps_zero`: exact zero
  distinguishing advantage at `L = 0` against every oracle distribution `mu`.
-/

namespace Cslib.Crypto.AIROM.SaltedRatchet

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain and Pure KDF-Chain Evaluation -/

/-- Domain-separated salted random-oracle domain for the symmetric KDF-chain:
`Sum.inl (c, ad)` derives the next chain key and `Sum.inr (c, ad)` derives the session key. -/
public abbrev RatchetDomain (Salt K AD : Type) :=
  Salt × ((K × AD) ⊕ (K × AD))

/-- The sequence of chain keys `c_0, c_1, ..., c_L` produced by the salted KDF-chain. -/
@[expose] public def ratchetChainKey {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin L → AD) : Fin (L + 1) → K :=
  Fin.induction c0 fun i prev => H (a, Sum.inl (prev, ad i))

/-- The initial chain key is `c0`. -/
@[simp] public theorem ratchetChainKey_zero {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin L → AD) :
    ratchetChainKey H a c0 ad 0 = c0 :=
  rfl

/-- Recurrence for successive chain keys `c_{i+1} = H (a, Sum.inl (c_i, ad i))`. -/
@[simp] public theorem ratchetChainKey_succ {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin L → AD) (i : Fin L) :
    ratchetChainKey H a c0 ad i.succ =
      H (a, Sum.inl (ratchetChainKey H a c0 ad i.castSucc, ad i)) := by
  simp [ratchetChainKey]

private theorem ratchetChainKey_tail {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin (L + 1) → AD) (j : Fin (L + 1)) :
    ratchetChainKey H a (H (a, Sum.inl (c0, ad 0))) (Fin.tail ad) j =
      ratchetChainKey H a c0 ad j.succ := by
  induction j using Fin.induction with
  | zero =>
    rw [ratchetChainKey_zero, show (0 : Fin (L + 1)).succ = (0 : Fin (L + 1)).succ from rfl,
      ratchetChainKey_succ]
    rfl
  | succ j ih =>
    rw [ratchetChainKey_succ, ih, show j.succ.succ = j.succ.succ from rfl,
      show ratchetChainKey H a c0 ad j.succ.succ =
        H (a, Sum.inl (ratchetChainKey H a c0 ad j.succ.castSucc, ad j.succ)) from
          ratchetChainKey_succ H a c0 ad j.succ]
    rfl

/-- Pure `O(L)` single-pass evaluation of an `L`-step salted symmetric KDF-chain from initial chain
key `c0` with public salt `a` and associated data `ad : Fin L -> AD`, returning the `L` session
keys (backed by a materialized length-`L` `Vector` with `O(1)` lookup) and the final chain key
`c_L`. -/
@[expose] public def ratchetEval {Salt K AD : Type} (H : RatchetDomain Salt K AD → K) (a : Salt)
    {L : ℕ} (c0 : K) (ad : Fin L → AD) : (Fin L → K) × K :=
  let rec
    /-- Single-pass tail-recursive accumulator for session keys and the final chain key. -/
    loop : (rem : ℕ) → (acc : Array K) → acc.size + rem = L → K → Vector K L × K
    | 0, acc, h, c => (⟨acc, by omega⟩, c)
    | rem + 1, acc, h, c =>
      let i : Fin L := ⟨acc.size, by omega⟩
      let k := H (a, Sum.inr (c, ad i))
      let c' := H (a, Sum.inl (c, ad i))
      have h' : (acc.push k).size + rem = L := by
        rw [Array.size_push]
        omega
      loop rem (acc.push k) h' c'
  let res := loop L (Array.emptyWithCapacity L) (Nat.zero_add L) c0
  (res.1.get, res.2)

private theorem ratchetEval_loop_spec {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin L → AD) :
    ∀ (rem : ℕ) (acc : Array K) (h : acc.size + rem = L) (c : K),
      c = ratchetChainKey H a c0 ad ⟨acc.size, by omega⟩ →
      (∀ (j : ℕ) (hj : j < acc.size),
        acc[j] = H (a, Sum.inr (ratchetChainKey H a c0 ad ⟨j, by omega⟩, ad ⟨j, by omega⟩))) →
      let res := ratchetEval.loop H a ad rem acc h c
      (∀ i : Fin L,
          res.1.get i = H (a, Sum.inr (ratchetChainKey H a c0 ad i.castSucc, ad i))) ∧
        res.2 = ratchetChainKey H a c0 ad (Fin.last L)
  | 0, acc, h, c, hc, hacc => by
    refine ⟨fun i => hacc i.val (by omega), ?_⟩
    simpa only [ratchetEval.loop, Fin.last, show acc.size = L by omega] using hc
  | rem + 1, acc, h, c, hc, hacc => by
    let i : Fin L := ⟨acc.size, by omega⟩
    let k := H (a, Sum.inr (c, ad i))
    let c' := H (a, Sum.inl (c, ad i))
    have h' : (acc.push k).size + rem = L := by
      rw [Array.size_push]
      omega
    have hc' : c' = ratchetChainKey H a c0 ad ⟨(acc.push k).size, by omega⟩ := by
      have hsucc : (⟨(acc.push k).size, by omega⟩ : Fin (L + 1)) = i.succ := by
        apply Fin.ext
        simp [i, Array.size_push]
      rw [hsucc, ratchetChainKey_succ]
      exact congrArg (fun x => H (a, Sum.inl (x, ad i))) hc
    have hacc' : ∀ (j : ℕ) (hj : j < (acc.push k).size),
        (acc.push k)[j] =
          H (a, Sum.inr (ratchetChainKey H a c0 ad ⟨j, by omega⟩, ad ⟨j, by omega⟩)) := by
      intro j hj
      by_cases hlt : j < acc.size
      · rw [Array.getElem_push_lt hlt]
        exact hacc j hlt
      · have hjeq : j = acc.size := by
          rw [Array.size_push] at hj
          omega
        subst hjeq
        rw [Array.getElem_push_eq]
        exact congrArg (fun x => H (a, Sum.inr (x, ad i))) hc
    exact ratchetEval_loop_spec H a c0 ad rem (acc.push k) h' c' hc' hacc'

/-- Each session key satisfies `k_i = H (a, Sum.inr (c_i, ad i))`. -/
public theorem ratchetEval_fst_eq {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin L → AD) (i : Fin L) :
    (ratchetEval H a c0 ad).1 i =
      H (a, Sum.inr (ratchetChainKey H a c0 ad i.castSucc, ad i)) :=
  (ratchetEval_loop_spec H a c0 ad L (Array.emptyWithCapacity L) (Nat.zero_add L) c0 rfl
    (fun _ hj => absurd hj (Nat.not_lt_zero _))).1 i

/-- The exposed final output of `ratchetEval` is `c_L`. -/
public theorem ratchetEval_snd_eq {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin L → AD) :
    (ratchetEval H a c0 ad).2 = ratchetChainKey H a c0 ad (Fin.last L) :=
  (ratchetEval_loop_spec H a c0 ad L (Array.emptyWithCapacity L) (Nat.zero_add L) c0 rfl
    (fun _ hj => absurd hj (Nat.not_lt_zero _))).2

/-- Unfold `ratchetEval` at `L = 0`. -/
@[simp] public theorem ratchetEval_zero {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) (c0 : K) (ad : Fin 0 → AD) :
    ratchetEval H a c0 ad = (Fin.elim0, c0) :=
  Prod.ext (funext fun i => i.elim0) (ratchetEval_snd_eq H a c0 ad)

/-- Unfold `ratchetEval` at successor length `L + 1`. -/
@[simp] public theorem ratchetEval_succ {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) {L : ℕ} (c0 : K) (ad : Fin (L + 1) → AD) :
    ratchetEval H a c0 ad =
      (Fin.cons (H (a, Sum.inr (c0, ad 0)))
          (ratchetEval H a (H (a, Sum.inl (c0, ad 0))) (Fin.tail ad)).1,
        (ratchetEval H a (H (a, Sum.inl (c0, ad 0))) (Fin.tail ad)).2) := by
  apply Prod.ext
  · funext i
    dsimp only
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [ratchetEval_fst_eq, Fin.cons_zero]
      rfl
    · rw [ratchetEval_fst_eq, Fin.cons_succ, ratchetEval_fst_eq,
        ratchetChainKey_tail H a c0 ad j.castSucc]
      rfl
  · dsimp only
    rw [ratchetEval_snd_eq, ratchetEval_snd_eq, ratchetChainKey_tail H a c0 ad (Fin.last L)]
    rfl

/-! ### Oracle Evaluation and Forward-Secure Ratchet Experiments -/

/-- Oracle-query evaluation of the `L`-step salted symmetric KDF-chain under salt `a`. -/
@[expose] public noncomputable def ratchetEvalM {Salt K AD : Type} (a : Salt) :
    {L : ℕ} → K → (Fin L → AD) →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) ((Fin L → K) × K)
  | 0, c, _ => pure (Fin.elim0, c)
  | _ + 1, c, ad => do
    let k0 ← ProbOracleComp.query (a, Sum.inr (c, ad 0))
    let c1 ← ProbOracleComp.query (a, Sum.inl (c, ad 0))
    let res ← ratchetEvalM a c1 (Fin.tail ad)
    pure (Fin.cons k0 res.1, res.2)

/-- `ratchetEvalM` makes at most `2 * L` oracle queries for `L` ratchet steps. -/
public theorem isQueryBounded_ratchetEvalM {Salt K AD : Type} (a : Salt) :
    ∀ {L : ℕ} (c0 : K) (ad : Fin L → AD), (ratchetEvalM a c0 ad).IsQueryBounded (2 * L)
  | 0, _, _ => .pure _ 0
  | L + 1, c0, ad => by
    unfold ratchetEvalM
    have hrest (k0 c1 : K) :
        (ratchetEvalM a c1 (Fin.tail ad) >>= fun res =>
          (pure (Fin.cons (α := fun _ => K) k0 res.1, res.2) :
            ProbOracleComp (fun _ : RatchetDomain Salt K AD => K)
              ((Fin (L + 1) → K) × K))).IsQueryBounded (2 * L) := by
      have hb := (isQueryBounded_ratchetEvalM a c1 (Fin.tail ad)).bind (m := 0) fun res =>
        OracleComp.IsCostBounded.pure (Fin.cons (α := fun _ => K) k0 res.1, res.2) 0
      simpa only [Nat.add_zero] using hb
    have hstep (k0 : K) :
        (ProbOracleComp.query (spec := fun _ : RatchetDomain Salt K AD => K)
            (a, Sum.inl (c0, ad 0)) >>= fun c1 =>
          ratchetEvalM a c1 (Fin.tail ad) >>= fun res =>
            pure (Fin.cons (α := fun _ => K) k0 res.1, res.2)).IsQueryBounded (1 + 2 * L) :=
      (IsQueryBounded.query (a, Sum.inl (c0, ad 0))).bind (m := 2 * L) fun c1 => hrest k0 c1
    exact ((IsQueryBounded.query (a, Sum.inr (c0, ad 0))).bind (m := 1 + 2 * L) hstep).mono
      (by omega)

/-- Running `ratchetEvalM` against any fixed oracle `H` returns `ratchetEval H`. -/
@[simp] public theorem run_ratchetEvalM {Salt K AD : Type} (H : RatchetDomain Salt K AD → K)
    (a : Salt) :
    ∀ {L : ℕ} (c0 : K) (ad : Fin L → AD),
      (ratchetEvalM a c0 ad).run (fun q => pure (H q)) = pure (ratchetEval H a c0 ad)
  | 0, _, _ => by simp [ratchetEvalM]
  | _ + 1, c0, ad => by
    simp [ratchetEvalM, run_bind, run_query, run_ratchetEvalM H a]

/-- Real `L`-step salted key-ratchet experiment: sample a uniform salt `a` and initial chain key
`c0`, run `L` ratchet steps with associated data `ad`, and hand `(a, k_0..k_{L-1}, c_L)` to `B`. -/
@[expose] public noncomputable def ratchetRealExp {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {L : ℕ}
    (ad : Fin L → AD)
    (B : Salt × (Fin L → K) × K → ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool) :
    ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let c0 ← ProbOracleComp.sample ($ᵗ K)
  let res ← ratchetEvalM a c0 ad
  B (a, res.1, res.2)

/-- Ideal `L`-step salted key-ratchet experiment: sample a uniform salt `a`, `L` independent
uniform session keys `u : Fin L -> K`, and an independent uniform final chain key `u_L : K`, and
hand `(a, u, u_L)` to `B`. -/
@[expose] public noncomputable def ratchetIdealExp {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (L : ℕ)
    (B : Salt × (Fin L → K) × K → ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool) :
    ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ks ← ProbOracleComp.sample ($ᵗ (Fin L → K))
  let cL ← ProbOracleComp.sample ($ᵗ K)
  B (a, ks, cL)

/-- Real `AI-ROM` game for the `L`-step salted symmetric key ratchet. -/
@[expose] public noncomputable def ratchetRealGame {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype AD] [DecidableEq AD] {S L : ℕ}
    (ad : Fin L → AD)
    (A : AIROMAdversary (RatchetDomain Salt K AD) K S (Salt × (Fin L → K) × K) Bool) : Game :=
  airomGame (ratchetRealExp ad) A

/-- Ideal `AI-ROM` game for the `L`-step salted symmetric key ratchet. -/
@[expose] public noncomputable def ratchetIdealGame {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype AD] [DecidableEq AD] {S : ℕ} (L : ℕ)
    (A : AIROMAdversary (RatchetDomain Salt K AD) K S (Salt × (Fin L → K) × K) Bool) : Game :=
  airomGame (ratchetIdealExp L) A

/-- `ratchetRealExp ad` lifts a `T`-query distinguisher to a `(2 * L + T)`-query program. -/
public theorem isQueryBounded_ratchetRealExp {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {L T : ℕ}
    (ad : Fin L → AD)
    {B : Salt × (Fin L → K) × K → ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ratchetRealExp ad B).IsQueryBounded (2 * L + T) := by
  unfold ratchetRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun c0 =>
      (isQueryBounded_ratchetEvalM a c0 ad).bind fun res => hB (a, res.1, res.2)

/-- `ratchetIdealExp L` lifts a `T`-query distinguisher to a `(2 * L + T)`-query program (using at
most `T` queries). -/
public theorem isQueryBounded_ratchetIdealExp {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {L T : ℕ}
    {B : Salt × (Fin L → K) × K → ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ratchetIdealExp L B).IsQueryBounded (2 * L + T) := by
  unfold ratchetIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin L → K))).bind fun ks =>
      (IsQueryBounded.sample ($ᵗ K)).bind fun cL => hB (a, ks, cL)).mono (by omega)

/-! ### Exact Zero-Advantage Edge Case (`L = 0`) -/

/-- With `L = 0` ratchet steps, `ratchetRealExp` and `ratchetIdealExp` induce identical games
against every oracle distribution `mu`. -/
public theorem ratchet_advantage_eq_zero_of_steps_zero {Salt K AD : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (mu : PMF (RatchetDomain Salt K AD → K)) (ad : Fin 0 → AD)
    (B : Salt × (Fin 0 → K) × K → ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool) :
    Game.advantage (evalAgainstOracle mu (ratchetRealExp ad B))
      (evalAgainstOracle mu (ratchetIdealExp 0 B)) = 0 := by
  have heq : evalAgainstOracle mu (ratchetRealExp ad B) =
      evalAgainstOracle mu (ratchetIdealExp 0 B) := by
    refine congrArg (mu.bind ·) (funext fun H => ?_)
    unfold ratchetRealExp ratchetIdealExp ratchetEvalM
    simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a => ?_)
    have hsub (ks : Fin 0 → K) : ks = Fin.elim0 := Subsingleton.elim _ _
    simp_rw [hsub]
    rw [PMF.bind_const]
  rw [heq, Game.advantage_self]

end Cslib.Crypto.AIROM.SaltedRatchet
