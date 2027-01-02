/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Data.Fintype.Prod

/-!
# Salted Random-Oracle Lamport One-Time Signature Definitions

Defines the salted random-oracle Lamport one-time signature scheme over a random oracle
`H : Salt x (Fin L x Bool) x K -> R`, with public key `pk (i, b) = H (a, (i, b), sk (i, b))`,
signature `sig i = sk (i, m i)`, and verification `forall i, H (a, (i, m i), sig i) = pk (i, m i)`.
All core scheme functions avoid recursive `Fin.cons` constructions.

Also defines the adaptive 1-signing-query `EUF-1-CMA` experiment (`saltedLamportExp`) and its
`AI-ROM` game (`saltedLamportGame`), along with oracle-evaluation correctness and exact query-count
bounds valid at all message lengths including `L = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLamport.LamportSK`,
  `Cslib.Crypto.AIROM.SaltedLamport.LamportPK`,
  `Cslib.Crypto.AIROM.SaltedLamport.LamportSig`,
  `Cslib.Crypto.AIROM.SaltedLamport.LamportOracleDom`: scheme key, signature, and oracle domain
  types.
* `Cslib.Crypto.AIROM.SaltedLamport.lamportPk`,
  `Cslib.Crypto.AIROM.SaltedLamport.lamportSign`,
  `Cslib.Crypto.AIROM.SaltedLamport.lamportVerify`: pure scheme algorithms.
* `Cslib.Crypto.AIROM.SaltedLamport.SaltedLamportChallenge`,
  `Cslib.Crypto.AIROM.SaltedLamport.SaltedLamportQuery`: adaptive adversary challenge and action
  types.
* `Cslib.Crypto.AIROM.SaltedLamport.lamportPkM`,
  `Cslib.Crypto.AIROM.SaltedLamport.lamportVerifyM`: oracle-query implementations of key derivation
  and signature verification.
* `Cslib.Crypto.AIROM.SaltedLamport.saltedLamportExp`,
  `Cslib.Crypto.AIROM.SaltedLamport.saltedLamportGame`: adaptive `EUF-1-CMA` experiment and its
  `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedLamport.lamportVerify_sign`: completeness of salted Lamport signing.
* `Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_lamportPkM`,
  `Cslib.Crypto.AIROM.SaltedLamport.run_lamportPkM`: query bound and evaluation of `lamportPkM`.
* `Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_lamportVerifyM`,
  `Cslib.Crypto.AIROM.SaltedLamport.run_lamportVerifyM`: query bound and evaluation of
  `lamportVerifyM`.
* `Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_saltedLamportExp`: `saltedLamportExp` turns a
  per-stage `T`-query adversary into a `(2 * T + 3 * L)`-query experiment.
* `Cslib.Crypto.AIROM.SaltedLamport.run_saltedLamportBody`: exact evaluation of the post-sampling
  `EUF-1-CMA` body against a fixed oracle `H`.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Scheme Types and Algorithms -/

/-- Lamport secret key assigning a secret value in `K` to each `(i, b) : Fin L x Bool`. -/
public abbrev LamportSK (L : ℕ) (K : Type) : Type := Fin L × Bool → K

/-- Lamport public key assigning a digest in `R` to each `(i, b) : Fin L x Bool`. -/
public abbrev LamportPK (L : ℕ) (R : Type) : Type := Fin L × Bool → R

/-- Lamport signature on an `L`-bit message: one preimage in `K` per message bit index. -/
public abbrev LamportSig (L : ℕ) (K : Type) : Type := Fin L → K

/-- Domain of the salted Lamport random oracle `H : Salt x (Fin L x Bool) x K -> R`. -/
public abbrev LamportOracleDom (Salt : Type) (L : ℕ) (K : Type) : Type :=
  Salt × (Fin L × Bool) × K

/-- Derive the salted Lamport public key `pk (i, b) = H (a, (i, b), sk (i, b))`. -/
@[expose] public def lamportPk {Salt K R : Type} {L : ℕ}
    (a : Salt) (H : LamportOracleDom Salt L K → R) (sk : LamportSK L K) : LamportPK L R :=
  fun ib => H (a, ib, sk ib)

/-- Sign an `L`-bit message `m` under secret key `sk` via `sig i = sk (i, m i)`. -/
@[expose] public def lamportSign {K : Type} {L : ℕ}
    (sk : LamportSK L K) (m : BitString L) : LamportSig L K :=
  fun i => sk (i, m i)

/-- Verify a salted Lamport signature `sig` on `m` under `(pk, a)` against oracle `H`. -/
@[expose] public def lamportVerify {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (H : LamportOracleDom Salt L K → R)
    (m : BitString L) (sig : LamportSig L K) : Bool :=
  decide (∀ i : Fin L, H (a, (i, m i), sig i) = pk (i, m i))

/-- Exact completeness of salted Lamport signing and verification. -/
@[simp] public theorem lamportVerify_sign {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (a : Salt) (H : LamportOracleDom Salt L K → R) (sk : LamportSK L K) (m : BitString L) :
    lamportVerify (lamportPk a H sk) a H m (lamportSign sk m) = true := by
  simp [lamportVerify, lamportPk, lamportSign]

/-! ### Adaptive `EUF-1-CMA` Types and Oracle Implementations -/

/-- Input passed to an adaptive `EUF-1-CMA` salted Lamport adversary: public salt `salt`,
public key `pk`, and optional `(state, sig)` returned from the single signing query. -/
public structure SaltedLamportChallenge (Salt : Type) (L : ℕ) (K R State : Type) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public key derived as `pk (i, b) = H (salt, (i, b), sk (i, b))`. -/
  pk : LamportPK L R
  /-- Private adversary state and signature returned from the signing query, if already made. -/
  reply : Option (State × LamportSig L K)

/-- Action output by an adaptive `EUF-1-CMA` salted Lamport adversary: request the single
signature on `msg` (passing `nextState` to stage 2), or submit a candidate forgery `(msg, sig)`. -/
public inductive SaltedLamportQuery (L : ℕ) (K State : Type) where
  /-- Request a signature on `msg`, passing `nextState` to the second stage. -/
  | sign (msg : BitString L) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : BitString L) (sig : LamportSig L K)

/-- Compute the first `n` pairs `(i, false), (i, true)` (`i.val < n`) of the salted Lamport public
key via oracle queries, accumulating into `acc` without `Fin.cons`. -/
@[expose] public def lamportPkStep {Salt K R : Type} {L : ℕ}
    (a : Salt) (sk : LamportSK L K) :
    (n : ℕ) → n ≤ L → LamportPK L R →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (LamportPK L R)
  | 0, _, acc => pure acc
  | n + 1, hn, acc => do
    let r0 ← ProbOracleComp.query (a, (⟨n, hn⟩, false), sk (⟨n, hn⟩, false))
    let r1 ← ProbOracleComp.query (a, (⟨n, hn⟩, true), sk (⟨n, hn⟩, true))
    lamportPkStep a sk n (Nat.le_of_succ_le hn) fun ib =>
      if ib = (⟨n, hn⟩, false) then r0
      else if ib = (⟨n, hn⟩, true) then r1
      else acc ib

/-- `lamportPkStep` makes at most `2 * n` oracle queries. -/
private theorem isQueryBounded_lamportPkStep {Salt K R : Type} {L : ℕ}
    (a : Salt) (sk : LamportSK L K) :
    ∀ (n : ℕ) (hn : n ≤ L) (acc : LamportPK L R),
      (lamportPkStep a sk n hn acc).IsQueryBounded (2 * n)
  | 0, _, acc => .pure acc 0
  | n + 1, hn, acc => by
    unfold lamportPkStep
    refine ((IsQueryBounded.query _).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ =>
        isQueryBounded_lamportPkStep a sk n (Nat.le_of_succ_le hn) _).mono (by omega)

/-- Evaluating `lamportPkStep` against a fixed oracle `H` fills all entries with `i.val < n`. -/
private theorem run_lamportPkStep {Salt K R : Type} {L : ℕ}
    (a : Salt) (H : LamportOracleDom Salt L K → R) (sk : LamportSK L K) :
    ∀ (n : ℕ) (hn : n ≤ L) (acc : LamportPK L R),
      (lamportPkStep a sk n hn acc).run (fun x => pure (H x)) =
        pure fun (i, b) => if i.val < n then H (a, (i, b), sk (i, b)) else acc (i, b)
  | 0, _, acc => by simp [lamportPkStep]
  | n + 1, hn, acc => by
    simp only [lamportPkStep, run_bind, run_query, pure_bind,
      run_lamportPkStep a H sk n (Nat.le_of_succ_le hn)]
    congr 1
    funext ⟨i, b⟩
    by_cases hlt : i.val < n
    · have hlt' : i.val < n + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · by_cases heq : i.val = n
      · have hi : i = ⟨n, hn⟩ := Fin.ext heq
        subst hi
        cases b
        · simp
        · simp
      · have hnot : ¬ i.val < n + 1 := by omega
        have hne : i ≠ ⟨n, hn⟩ := fun h => heq (congrArg Fin.val h)
        simp [hlt, hnot, hne]

/-- Oracle-query derivation of the salted Lamport public key `lamportPk`. -/
@[expose] public noncomputable def lamportPkM {Salt K R : Type} {L : ℕ} [Nonempty R]
    (a : Salt) (sk : LamportSK L K) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (LamportPK L R) :=
  lamportPkStep a sk L le_rfl (fun _ => Classical.arbitrary R)

/-- `lamportPkM` makes at most `2 * L` oracle queries. -/
public theorem isQueryBounded_lamportPkM {Salt K R : Type} {L : ℕ} [Nonempty R]
    (a : Salt) (sk : LamportSK L K) :
    (lamportPkM (R := R) a sk).IsQueryBounded (2 * L) :=
  isQueryBounded_lamportPkStep a sk L le_rfl _

/-- Evaluating `lamportPkM` against a fixed oracle `H` returns `lamportPk a H sk`. -/
@[simp] public theorem run_lamportPkM {Salt K R : Type} {L : ℕ} [Nonempty R]
    (a : Salt) (H : LamportOracleDom Salt L K → R) (sk : LamportSK L K) :
    (lamportPkM a sk).run (fun x => pure (H x)) = pure (lamportPk a H sk) := by
  unfold lamportPkM
  rw [run_lamportPkStep]
  congr 1
  funext ⟨i, b⟩
  simp [i.isLt, lamportPk]

/-- Check the first `n` bit positions (`i.val < n`) of a salted Lamport signature against `H`. -/
@[expose] public def lamportVerifyStep {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (m : BitString L) (sig : LamportSig L K) :
    (n : ℕ) → n ≤ L → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
  | 0, _ => pure true
  | n + 1, hn => do
    let r ← ProbOracleComp.query (a, (⟨n, hn⟩, m ⟨n, hn⟩), sig ⟨n, hn⟩)
    if r = pk (⟨n, hn⟩, m ⟨n, hn⟩) then
      lamportVerifyStep pk a m sig n (Nat.le_of_succ_le hn)
    else
      pure false

/-- `lamportVerifyStep` makes at most `n` oracle queries. -/
private theorem isQueryBounded_lamportVerifyStep {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (m : BitString L) (sig : LamportSig L K) :
    ∀ (n : ℕ) (hn : n ≤ L), (lamportVerifyStep pk a m sig n hn).IsQueryBounded n
  | 0, _ => .pure true 0
  | n + 1, hn => by
    unfold lamportVerifyStep
    refine ((IsQueryBounded.query _).bind (m := n) fun r => ?_).mono (by omega)
    split_ifs
    · exact isQueryBounded_lamportVerifyStep pk a m sig n (Nat.le_of_succ_le hn)
    · exact .pure false n

/-- Evaluating `lamportVerifyStep` against `H` checks all positions with `i.val < n`. -/
private theorem run_lamportVerifyStep {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (H : LamportOracleDom Salt L K → R)
    (m : BitString L) (sig : LamportSig L K) :
    ∀ (n : ℕ) (hn : n ≤ L),
      (lamportVerifyStep pk a m sig n hn).run (fun x => pure (H x)) =
        pure (decide (∀ i : Fin L, i.val < n → H (a, (i, m i), sig i) = pk (i, m i)))
  | 0, _ => by simp [lamportVerifyStep]
  | n + 1, hn => by
    simp only [lamportVerifyStep, run_bind, run_query, pure_bind]
    by_cases hlast : H (a, (⟨n, hn⟩, m ⟨n, hn⟩), sig ⟨n, hn⟩) = pk (⟨n, hn⟩, m ⟨n, hn⟩)
    · rw [ite_eq_left hlast, run_lamportVerifyStep pk a H m sig n (Nat.le_of_succ_le hn)]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      refine ⟨fun h i hi => ?_, fun h i hi => h i (Nat.lt_succ_of_lt hi)⟩
      by_cases hlt : i.val < n
      · exact h i hlt
      · have hval : i.val = n := by omega
        have hi' : i = ⟨n, hn⟩ := Fin.ext hval
        subst hi'
        exact hlast
    · rw [ite_eq_right hlast, run_pure]
      congr 1
      exact (decide_eq_false fun h => hlast (h ⟨n, hn⟩ (Nat.lt_succ_self n))).symm

/-- Oracle-query implementation of `lamportVerify`. -/
@[expose] public def lamportVerifyM {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (m : BitString L) (sig : LamportSig L K) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool :=
  lamportVerifyStep pk a m sig L le_rfl

/-- `lamportVerifyM` makes at most `L` oracle queries. -/
public theorem isQueryBounded_lamportVerifyM {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (m : BitString L) (sig : LamportSig L K) :
    (lamportVerifyM pk a m sig).IsQueryBounded L :=
  isQueryBounded_lamportVerifyStep pk a m sig L le_rfl

/-- Evaluating `lamportVerifyM` against a fixed oracle `H` returns `lamportVerify`. -/
@[simp] public theorem run_lamportVerifyM {Salt K R : Type} {L : ℕ} [DecidableEq R]
    (pk : LamportPK L R) (a : Salt) (H : LamportOracleDom Salt L K → R)
    (m : BitString L) (sig : LamportSig L K) :
    (lamportVerifyM pk a m sig).run (fun x => pure (H x)) =
      pure (lamportVerify pk a H m sig) := by
  unfold lamportVerifyM lamportVerify
  rw [run_lamportVerifyStep]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

/-! ### Adaptive `EUF-1-CMA` Experiment and `AI-ROM` Game -/

/-- Post-sampling body of the adaptive 1-signing-query `EUF-1-CMA` experiment for salted Lamport
signatures, given salt `a`, secret key `sk`, and online adversary `B`. -/
@[expose] public noncomputable def saltedLamportBody {Salt K R State : Type} {L : ℕ}
    [Nonempty R] [DecidableEq R] (a : Salt) (sk : LamportSK L K)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool := do
  let pk ← lamportPkM a sk
  match ← B ⟨a, pk, none⟩ with
  | .forge m sig => lamportVerifyM pk a m sig
  | .sign m0 st =>
    match ← B ⟨a, pk, some (st, lamportSign sk m0)⟩ with
    | .sign _ _ => pure false
    | .forge m sig =>
      let ok ← lamportVerifyM pk a m sig
      return decide (m ≠ m0) && ok

/-- Adaptive 1-signing-query `EUF-1-CMA` experiment for salted Lamport signatures: samples a
uniform public salt `a <- Salt` and uniform secret key `sk <- Fin L x Bool -> K`, derives
`pk (i, b) = H (a, (i, b), sk (i, b))`, allows `B` to optionally request one signature on a chosen
message `m0`, and accepts a valid forgery `(m, sig)` distinct from `m0` (if signed). -/
@[expose] public noncomputable def saltedLamportExp {Salt K R State : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R] [DecidableEq R]
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ (LamportSK L K))
  saltedLamportBody a sk B

/-- The `AI-ROM` adaptive `EUF-1-CMA` game for salted Lamport one-time signatures. -/
@[expose] public noncomputable def saltedLamportGame {Salt K R State : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (LamportOracleDom Salt L K) R S
      (SaltedLamportChallenge Salt L K R State) (SaltedLamportQuery L K State)) : Game :=
  airomGame saltedLamportExp A

/-- `saltedLamportExp` turns a per-stage `T`-query adversary into a `(2 * T + 3 * L)`-query
experiment. -/
public theorem isQueryBounded_saltedLamportExp {Salt K R State : Type} {L T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R] [DecidableEq R]
    {B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedLamportExp B).IsQueryBounded (2 * T + 3 * L) := by
  unfold saltedLamportExp saltedLamportBody
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + 3 * L) fun a =>
    ((IsQueryBounded.sample ($ᵗ (LamportSK L K))).bind (m := 2 * T + 3 * L) fun sk => ?_).mono
      (by omega)).mono (by omega)
  have hbody : (lamportPkM (R := R) a sk >>= fun pk =>
      B ⟨a, pk, none⟩ >>= fun resp => match resp with
        | .forge m sig => lamportVerifyM pk a m sig
        | .sign m0 st => B ⟨a, pk, some (st, lamportSign sk m0)⟩ >>= fun resp2 =>
            match resp2 with
            | .sign _ _ => pure false
            | .forge m sig => lamportVerifyM pk a m sig >>= fun ok =>
                pure (decide (m ≠ m0) && ok)).IsQueryBounded (2 * L + (T + (T + L))) := by
    refine (isQueryBounded_lamportPkM a sk).bind fun pk =>
      (hB ⟨a, pk, none⟩).bind fun resp => ?_
    cases resp with
    | forge m sig => exact (isQueryBounded_lamportVerifyM pk a m sig).mono (by omega)
    | sign m0 st =>
      refine (hB ⟨a, pk, some (st, lamportSign sk m0)⟩).bind fun resp2 => ?_
      cases resp2 with
      | sign _ _ => exact .pure false L
      | forge m sig =>
        exact (isQueryBounded_lamportVerifyM pk a m sig).bind fun ok => .pure _ 0
  exact hbody.mono (by omega)

/-- Evaluating `saltedLamportBody` against a fixed oracle `H` simplifies `lamportPkM` and
`lamportVerifyM` to `lamportPk` and `lamportVerify`. -/
public theorem run_saltedLamportBody {Salt K R State : Type} {L : ℕ}
    [Nonempty R] [DecidableEq R] (a : Salt) (H : LamportOracleDom Salt L K → R)
    (sk : LamportSK L K)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    (saltedLamportBody a sk B).run (fun x => pure (H x)) =
      let pk := lamportPk a H sk
      (B ⟨a, pk, none⟩).run (fun x => pure (H x)) >>= fun resp =>
        match resp with
        | .forge m sig => pure (lamportVerify pk a H m sig)
        | .sign m0 st =>
          (B ⟨a, pk, some (st, lamportSign sk m0)⟩).run (fun x => pure (H x)) >>= fun resp2 =>
            match resp2 with
            | .sign _ _ => pure false
            | .forge m sig => pure (decide (m ≠ m0) && lamportVerify pk a H m sig) := by
  unfold saltedLamportBody
  simp only [run_bind, run_lamportPkM, pure_bind]
  refine congrArg (((B ⟨a, lamportPk a H sk, none⟩).run (fun x => pure (H x))) >>= ·)
    (funext fun resp => ?_)
  cases resp with
  | forge m sig => exact run_lamportVerifyM _ a H m sig
  | sign m0 st =>
    dsimp only
    rw [run_bind]
    refine congrArg (((B ⟨a, lamportPk a H sk, some (st, lamportSign sk m0)⟩).run
      (fun x => pure (H x))) >>= ·) (funext fun resp2 => ?_)
    cases resp2 with
    | sign _ _ => rfl
    | forge m sig => simp [run_lamportVerifyM]

end Cslib.Crypto.AIROM.SaltedLamport
