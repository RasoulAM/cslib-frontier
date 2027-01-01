/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle HORS Definitions in `BF-ROM` and `AI-ROM`

Core types, key generation, signing, verification, subset-resilience predicates, and adaptive
`r`-signing-query `EUF-r-CMA` experiments/games for salted Hash-to-Obtain-Random-Subset (`HORS`)
few-time hash-based signatures over a random oracle `H : Salt x Fin t x K -> R`:

* Public key: `pk i = H (a, i, sk i)` for `i : Fin t`, where `a <- Salt` is a uniform public salt
  and `sk : Fin t -> K` has i.i.d. uniform secret-key coordinates.
* Signing: given subset map `S : Msg -> Fin k -> Fin t`, `horsSign S sk m j = sk (S m j)`.
* Verification: `horsVerify S H a pk m sig` checks `H (a, S m j, sig j) = pk (S m j)` for all
  `j : Fin k`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHORS.HorsChallenge`,
  `Cslib.Crypto.AIROM.SaltedHORS.HorsQuery`: adversary input and response types for adaptive
  `EUF-r-CMA`.
* `Cslib.Crypto.AIROM.SaltedHORS.horsPk`, `Cslib.Crypto.AIROM.SaltedHORS.horsSign`,
  `Cslib.Crypto.AIROM.SaltedHORS.horsVerify`: pure key generation, signing, and verification.
* `Cslib.Crypto.AIROM.SaltedHORS.IsUncovered`,
  `Cslib.Crypto.AIROM.SaltedHORS.firstUncovered`,
  `Cslib.Crypto.AIROM.SaltedHORS.IsSubsetResilient`: uncovered-index and `r`-subset-resilience
  predicates for a subset family `S : Msg -> Fin k -> Fin t`.
* `Cslib.Crypto.AIROM.SaltedHORS.saltedHorsLoopWith`,
  `Cslib.Crypto.AIROM.SaltedHORS.saltedHorsUncoveredExp`,
  `Cslib.Crypto.AIROM.SaltedHORS.saltedHorsUncoveredGame`,
  `Cslib.Crypto.AIROM.SaltedHORS.saltedHorsExp`,
  `Cslib.Crypto.AIROM.SaltedHORS.saltedHorsGame`: adaptive `r`-signing-query `EUF-r-CMA`
  experiments and `AI-ROM` games (both unconditional uncovered-index and standard).

## Main results

* `Cslib.Crypto.AIROM.SaltedHORS.horsVerify_sign`: exact signing-verification completeness.
* `Cslib.Crypto.AIROM.SaltedHORS.saltedHorsExp_eq_uncovered_of_isSubsetResilient`: under
  `IsSubsetResilient S r`, the standard `EUF-r-CMA` experiment equals the uncovered-index variant.
* `Cslib.Crypto.AIROM.SaltedHORS.isQueryBounded_saltedHorsUncoveredExp`,
  `Cslib.Crypto.AIROM.SaltedHORS.isQueryBounded_saltedHorsExp`: exact experiment query bound
  `t + (r + 1) * T + k`.
-/

namespace Cslib.Crypto.AIROM.SaltedHORS

open Cslib.ProbOracleComp
open scoped Probability

/-! ### Scheme Records, Algorithms, and Completeness -/

/-- Per-round input given to an adaptive `EUF-r-CMA` adversary against salted HORS: the public
salt `salt`, the `t`-element public key `pk`, and the optional previous `(state, sig)` reply. -/
public structure HorsChallenge (Salt : Type) (t k : ℕ) (K R State : Type) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public key vector `i |-> H (salt, i, sk i)`. -/
  pk : Fin t → R
  /-- Saved adversary state and signature returned from the preceding signing query, if any. -/
  reply : Option (State × (Fin k → K))

/-- Adaptive `EUF-r-CMA` adversary action: request a signature on `msg` or submit a forgery. -/
public inductive HorsQuery (Msg : Type) (k : ℕ) (K State : Type) where
  /-- Request a signature on `msg`, saving `nextState` for the next round. -/
  | sign (msg : Msg) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : Msg) (sig : Fin k → K)

/-- Salted HORS public key: `pk i = H (a, i, sk i)`. -/
@[expose] public def horsPk {Salt K R : Type} {t : ℕ}
    (H : Salt × Fin t × K → R) (a : Salt) (sk : Fin t → K) : Fin t → R :=
  fun i => H (a, i, sk i)

/-- Salted HORS signing: reveals `sk (S m j)` for each `j : Fin k`. -/
@[expose] public def horsSign {K Msg : Type} {t k : ℕ}
    (S : Msg → Fin k → Fin t) (sk : Fin t → K) (m : Msg) : Fin k → K :=
  fun j => sk (S m j)

/-- Salted HORS verification: checks `H (a, S m j, sig j) = pk (S m j)` for all `j : Fin k`. -/
@[expose] public def horsVerify {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (H : Salt × Fin t × K → R)
    (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) : Bool :=
  decide (∀ j : Fin k, H (a, S m j, sig j) = pk (S m j))

/-- Exact completeness of salted HORS signing and verification. -/
@[simp] public theorem horsVerify_sign {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (H : Salt × Fin t × K → R)
    (a : Salt) (sk : Fin t → K) (m : Msg) :
    horsVerify S H a (horsPk H a sk) m (horsSign S sk m) = true := by
  simp [horsVerify, horsPk, horsSign]

/-! ### Subset Resilience and Uncovered Indices -/

/-- Message `m` has an index `S m j` not covered by any message in `log`. -/
@[expose] public def IsUncovered {Msg : Type} {t k : ℕ}
    (S : Msg → Fin k → Fin t) (log : List Msg) (m : Msg) : Prop :=
  ∃ j : Fin k, ∀ m' ∈ log, ∀ j' : Fin k, S m' j' ≠ S m j

/-- Computable selection of the smallest `j : Fin k` whose slot `S m j` is uncovered by `log`. -/
@[expose] public def firstUncovered {Msg : Type} {t k : ℕ}
    (S : Msg → Fin k → Fin t) (log : List Msg) (m : Msg) : Option (Fin k) :=
  (List.finRange k).find? fun j => decide (∀ m' ∈ log, ∀ j' : Fin k, S m' j' ≠ S m j)

/-- `firstUncovered S log m` succeeds iff `IsUncovered S log m` holds. -/
public theorem firstUncovered_isSome_iff {Msg : Type} {t k : ℕ}
    (S : Msg → Fin k → Fin t) (log : List Msg) (m : Msg) :
    (firstUncovered S log m).isSome ↔ IsUncovered S log m := by
  simp [firstUncovered, List.find?_isSome, IsUncovered]

/-- Any position returned by `firstUncovered S log m` is genuinely uncovered by `log`. -/
public theorem firstUncovered_spec {Msg : Type} {t k : ℕ}
    {S : Msg → Fin k → Fin t} {log : List Msg} {m : Msg} {j : Fin k}
    (h : firstUncovered S log m = some j) :
    ∀ m' ∈ log, ∀ j' : Fin k, S m' j' ≠ S m j := by
  have hp := List.find?_some h
  simpa using hp

/-- Subset family `S` is `r`-subset-resilient if no list of at most `r` messages covers the subset
of any fresh message `m not in log`. -/
@[expose] public def IsSubsetResilient {Msg : Type} {t k : ℕ}
    (S : Msg → Fin k → Fin t) (r : ℕ) : Prop :=
  ∀ (log : List Msg), log.length ≤ r → ∀ m : Msg, m ∉ log → IsUncovered S log m

/-! ### Oracle Programs for Public-Key Evaluation and Verification -/

/-- Recursive oracle computation filling coordinates `0, ..., n - 1` of `horsPk`. -/
@[expose] public noncomputable def horsPkAcc {Salt K R : Type} {t : ℕ}
    (a : Salt) (sk : Fin t → K) :
    (n : ℕ) → n ≤ t → (Fin t → R) →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (Fin t → R)
  | 0, _, acc => pure acc
  | n + 1, hn, acc => do
    let i : Fin t := ⟨n, hn⟩
    let y ← ProbOracleComp.query (a, i, sk i)
    horsPkAcc a sk n (Nat.le_of_succ_le hn) (Function.update acc i y)

/-- Oracle computation evaluating `horsPk H a sk` using exactly `t` oracle queries. -/
@[expose] public noncomputable def horsPkM {Salt K R : Type} {t : ℕ} [Nonempty R]
    (a : Salt) (sk : Fin t → K) :
    ProbOracleComp (fun _ : Salt × Fin t × K => R) (Fin t → R) :=
  horsPkAcc a sk t le_rfl fun _ => Classical.choice ‹Nonempty R›

private theorem run_horsPkAcc {Salt K R : Type} {t : ℕ}
    (H : Salt × Fin t × K → R) (a : Salt) (sk : Fin t → K) :
    ∀ (n : ℕ) (hn : n ≤ t) (acc : Fin t → R),
      (horsPkAcc a sk n hn acc).run (fun x => pure (H x)) =
        pure (fun i => if i.val < n then H (a, i, sk i) else acc i)
  | 0, _, acc => by simp [horsPkAcc]
  | n + 1, hn, acc => by
    simp only [horsPkAcc, run_bind, run_query, pure_bind]
    rw [run_horsPkAcc H a sk n (Nat.le_of_succ_le hn)]
    congr 1
    funext i
    by_cases hlt : i.val < n
    · have hlt' : i.val < n + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · by_cases heq : i.val = n
      · have hi : i = ⟨n, hn⟩ := Fin.ext heq
        simp [hi]
      · have hgt : ¬ i.val < n + 1 := by omega
        have hne : i ≠ ⟨n, hn⟩ := fun h => heq (congrArg Fin.val h)
        simp [hlt, hgt, hne]

/-- Evaluating `horsPkM a sk` against a fixed oracle `H` returns `pure (horsPk H a sk)`. -/
@[simp] public theorem run_horsPkM {Salt K R : Type} {t : ℕ} [Nonempty R]
    (H : Salt × Fin t × K → R) (a : Salt) (sk : Fin t → K) :
    (horsPkM (R := R) a sk).run (fun x => pure (H x)) = pure (horsPk H a sk) := by
  unfold horsPkM
  rw [run_horsPkAcc]
  congr 1
  funext i
  simp [horsPk, i.isLt]

private theorem isQueryBounded_horsPkAcc {Salt K R : Type} {t : ℕ}
    (a : Salt) (sk : Fin t → K) :
    ∀ (n : ℕ) (hn : n ≤ t) (acc : Fin t → R),
      (horsPkAcc a sk n hn acc).IsQueryBounded n
  | 0, _, acc => .pure acc 0
  | n + 1, hn, acc => by
    refine ((IsQueryBounded.query (a, (⟨n, hn⟩ : Fin t), sk ⟨n, hn⟩)).bind fun y =>
      isQueryBounded_horsPkAcc a sk n (Nat.le_of_succ_le hn) _).mono (by omega)

/-- `horsPkM` makes at most `t` oracle queries. -/
public theorem isQueryBounded_horsPkM {Salt K R : Type} {t : ℕ} [Nonempty R]
    (a : Salt) (sk : Fin t → K) :
    (horsPkM (R := R) a sk).IsQueryBounded t :=
  isQueryBounded_horsPkAcc a sk t le_rfl _

/-- Recursive oracle computation checking verification positions `0, ..., n - 1`. -/
@[expose] public noncomputable def horsVerifyAcc {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) :
    (n : ℕ) → n ≤ k → Bool → ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool
  | 0, _, ok => pure ok
  | n + 1, hn, ok => do
    let j : Fin k := ⟨n, hn⟩
    let y ← ProbOracleComp.query (a, S m j, sig j)
    horsVerifyAcc S a pk m sig n (Nat.le_of_succ_le hn) (ok && decide (y = pk (S m j)))

/-- Oracle computation evaluating `horsVerify S H a pk m sig` using exactly `k` queries. -/
@[expose] public noncomputable def horsVerifyM {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) :
    ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool :=
  horsVerifyAcc S a pk m sig k le_rfl true

private theorem run_horsVerifyAcc {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (H : Salt × Fin t × K → R)
    (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) :
    ∀ (n : ℕ) (hn : n ≤ k) (ok : Bool),
      (horsVerifyAcc S a pk m sig n hn ok).run (fun x => pure (H x)) =
        pure (ok && decide (∀ j : Fin k, j.val < n → H (a, S m j, sig j) = pk (S m j)))
  | 0, _, ok => by simp [horsVerifyAcc]
  | n + 1, hn, ok => by
    simp only [horsVerifyAcc, run_bind, run_query, pure_bind]
    rw [run_horsVerifyAcc S H a pk m sig n (Nat.le_of_succ_le hn)]
    congr 1
    by_cases hok : ok = true
    · subst hok
      have hiff :
          (H (a, S m ⟨n, hn⟩, sig ⟨n, hn⟩) = pk (S m ⟨n, hn⟩) ∧
            ∀ j : Fin k, j.val < n → H (a, S m j, sig j) = pk (S m j)) ↔
          (∀ j : Fin k, j.val < n + 1 → H (a, S m j, sig j) = pk (S m j)) := by
        constructor
        · rintro ⟨hlast, hprev⟩ j hj
          by_cases hlt : j.val < n
          · exact hprev j hlt
          · have hj_val : j.val = n :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hlt)
            exact (Fin.ext hj_val : j = ⟨n, hn⟩) ▸ hlast
        · intro hall
          exact ⟨hall ⟨n, hn⟩ (Nat.lt_succ_self n), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩
      rw [Bool.true_and, Bool.true_and, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, decide_eq_true_eq]
      exact hiff
    · simp [Bool.eq_false_iff.mpr hok]

/-- Evaluating `horsVerifyM` against `H` returns `pure (horsVerify S H a pk m sig)`. -/
@[simp] public theorem run_horsVerifyM {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (H : Salt × Fin t × K → R)
    (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) :
    (horsVerifyM S a pk m sig).run (fun x => pure (H x)) =
      pure (horsVerify S H a pk m sig) := by
  unfold horsVerifyM horsVerify
  rw [run_horsVerifyAcc]
  congr 1
  simp

private theorem isQueryBounded_horsVerifyAcc {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) :
    ∀ (n : ℕ) (hn : n ≤ k) (ok : Bool),
      (horsVerifyAcc S a pk m sig n hn ok).IsQueryBounded n
  | 0, _, ok => .pure ok 0
  | n + 1, hn, ok => by
    refine ((IsQueryBounded.query (a, S m ⟨n, hn⟩, sig ⟨n, hn⟩)).bind fun _ =>
      isQueryBounded_horsVerifyAcc S a pk m sig n (Nat.le_of_succ_le hn) _).mono (by omega)

/-- `horsVerifyM` makes at most `k` oracle queries. -/
public theorem isQueryBounded_horsVerifyM {Salt K R Msg : Type} {t k : ℕ} [DecidableEq R]
    (S : Msg → Fin k → Fin t) (a : Salt) (pk : Fin t → R) (m : Msg) (sig : Fin k → K) :
    (horsVerifyM S a pk m sig).IsQueryBounded k :=
  isQueryBounded_horsVerifyAcc S a pk m sig k le_rfl true

/-! ### Adaptive `EUF-r-CMA` Experiments and `AI-ROM` Games -/

/-- Adaptive `r`-signing-query loop for salted HORS. When `checkUncov = true`, winning forgeries
must additionally satisfy `(firstUncovered S log m).isSome`. -/
@[expose] public noncomputable def saltedHorsLoopWith {Salt K R Msg State : Type} {t k : ℕ}
    [DecidableEq Msg] [DecidableEq R]
    (checkUncov : Bool) (S : Msg → Fin k → Fin t) (a : Salt) (pk : Fin t → R) (sk : Fin t → K)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ℕ → List Msg → Option (State × (Fin k → K)) →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool
  | rem, log, st => do
    match ← B ⟨a, pk, st⟩ with
    | .forge m sig =>
      let ok ← horsVerifyM S a pk m sig
      return decide (m ∉ log ∧ (!checkUncov || (firstUncovered S log m).isSome) = true ∧ ok = true)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        saltedHorsLoopWith checkUncov S a pk sk B rem' (m :: log) (some (st', horsSign S sk m))

/-- Under `IsSubsetResilient S r0`, checking `firstUncovered` is redundant whenever
`log.length + rem <= r0`. -/
public theorem saltedHorsLoopWith_eq_of_isSubsetResilient {Salt K R Msg State : Type} {t k : ℕ}
    [DecidableEq Msg] [DecidableEq R]
    {S : Msg → Fin k → Fin t} {r₀ : ℕ} (hres : IsSubsetResilient S r₀)
    (a : Salt) (pk : Fin t → R) (sk : Fin t → K)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ∀ (rem : ℕ) (log : List Msg) (st : Option (State × (Fin k → K))),
      log.length + rem ≤ r₀ →
      saltedHorsLoopWith false S a pk sk B rem log st =
        saltedHorsLoopWith true S a pk sk B rem log st
  | rem, log, st, hlen => by
    unfold saltedHorsLoopWith
    refine congrArg (B ⟨a, pk, st⟩ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge m sig =>
      refine congrArg (horsVerifyM S a pk m sig >>= ·) (funext fun ok => ?_)
      by_cases hm : m ∉ log
      · have hsome : (firstUncovered S log m).isSome = true :=
          (firstUncovered_isSome_iff S log m).mpr (hres log (by omega) m hm)
        simp [hm, hsome]
      · simp [hm]
    | sign m st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        exact saltedHorsLoopWith_eq_of_isSubsetResilient hres a pk sk B rem' (m :: log)
          (some (st', horsSign S sk m)) (by
            rw [List.length_cons]
            omega)

/-- Unconditional uncovered-index `EUF-r-CMA` experiment for salted HORS: samples uniform salt
`a <- Salt` and secret key `sk <- Fin t -> K`, computes `pk` via `horsPkM`, and runs
`saltedHorsLoopWith true`. -/
@[expose] public noncomputable def saltedHorsUncoveredExp {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R]
    [DecidableEq Msg] [DecidableEq R]
    (S : Msg → Fin k → Fin t) (r : ℕ)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ (Fin t → K))
  let pk ← horsPkM a sk
  saltedHorsLoopWith true S a pk sk B r [] none

/-- Standard `EUF-r-CMA` experiment for salted HORS (requires `m not in log` and valid
signature). -/
@[expose] public noncomputable def saltedHorsExp {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R]
    [DecidableEq Msg] [DecidableEq R]
    (S : Msg → Fin k → Fin t) (r : ℕ)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    ProbOracleComp (fun _ : Salt × Fin t × K => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ (Fin t → K))
  let pk ← horsPkM a sk
  saltedHorsLoopWith false S a pk sk B r [] none

/-- Under `IsSubsetResilient S r`, `saltedHorsExp S r` coincides identically with
`saltedHorsUncoveredExp S r`. -/
public theorem saltedHorsExp_eq_uncovered_of_isSubsetResilient {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R]
    [DecidableEq Msg] [DecidableEq R]
    {S : Msg → Fin k → Fin t} {r : ℕ} (hres : IsSubsetResilient S r)
    (B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)) :
    saltedHorsExp S r B = saltedHorsUncoveredExp S r B := by
  unfold saltedHorsExp saltedHorsUncoveredExp
  refine congrArg _ (funext fun a => congrArg _ (funext fun sk => congrArg _ (funext fun pk => ?_)))
  exact saltedHorsLoopWith_eq_of_isSubsetResilient hres a pk sk B r [] none (by simp)

/-- The `AI-ROM` uncovered-index `EUF-r-CMA` game for salted HORS. -/
@[expose] public noncomputable def saltedHorsUncoveredGame {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    [DecidableEq Msg]
    {S_adv : ℕ} (S : Msg → Fin k → Fin t) (r : ℕ)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State)) : Game :=
  airomGame (saltedHorsUncoveredExp S r) A

/-- The `AI-ROM` standard `EUF-r-CMA` game for salted HORS. -/
@[expose] public noncomputable def saltedHorsGame {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    [DecidableEq Msg]
    {S_adv : ℕ} (S : Msg → Fin k → Fin t) (r : ℕ)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State)) : Game :=
  airomGame (saltedHorsExp S r) A

/-- Under `IsSubsetResilient S r`, `saltedHorsGame` equals `saltedHorsUncoveredGame`. -/
public theorem saltedHorsGame_eq_uncovered_of_isSubsetResilient {Salt K R Msg State : Type}
    {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    [DecidableEq Msg]
    {S_adv : ℕ} {S : Msg → Fin k → Fin t} {r : ℕ} (hres : IsSubsetResilient S r)
    (A : AIROMAdversary (Salt × Fin t × K) R S_adv
      (HorsChallenge Salt t k K R State) (HorsQuery Msg k K State)) :
    saltedHorsGame S r A = saltedHorsUncoveredGame S r A := by
  unfold saltedHorsGame saltedHorsUncoveredGame airomGame
  exact congrArg _ (funext fun H => congrArg _ (by
    rw [saltedHorsExp_eq_uncovered_of_isSubsetResilient hres]))

private theorem isQueryBounded_saltedHorsLoopWith {Salt K R Msg State : Type} {t k : ℕ}
    [DecidableEq Msg] [DecidableEq R] {T : ℕ}
    (checkUncov : Bool) (S : Msg → Fin k → Fin t) (a : Salt) (pk : Fin t → R) (sk : Fin t → K)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List Msg) (st : Option (State × (Fin k → K))),
      (saltedHorsLoopWith checkUncov S a pk sk B rem log st).IsQueryBounded ((rem + 1) * T + k)
  | 0, log, st => by
    unfold saltedHorsLoopWith
    refine ((hB ⟨a, pk, st⟩).bind (m := k) fun resp => ?_).mono (by simp)
    cases resp with
    | forge m sig =>
      exact (isQueryBounded_horsVerifyM S a pk m sig).bind fun _ => .pure _ 0
    | sign _ _ => exact .pure false k
  | rem' + 1, log, st => by
    unfold saltedHorsLoopWith
    refine ((hB ⟨a, pk, st⟩).bind (m := (rem' + 1) * T + k) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | forge m sig =>
      exact ((isQueryBounded_horsVerifyM S a pk m sig).bind fun _ => .pure _ 0).mono (by omega)
    | sign m st' =>
      exact isQueryBounded_saltedHorsLoopWith checkUncov S a pk sk hB rem' (m :: log)
        (some (st', horsSign S sk m))

private theorem isQueryBounded_horsExpWith {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R]
    [DecidableEq Msg] [DecidableEq R] {r T : ℕ}
    (checkUncov : Bool) (S : Msg → Fin k → Fin t)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
      ProbOracleComp.sample ($ᵗ (Fin t → K)) >>= fun sk =>
        horsPkM a sk >>= fun pk =>
          saltedHorsLoopWith checkUncov S a pk sk B r [] none).IsQueryBounded
      (t + (r + 1) * T + k) := by
  simpa only [zero_add, add_assoc] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin t → K))).bind fun sk =>
      (isQueryBounded_horsPkM a sk).bind fun pk =>
        isQueryBounded_saltedHorsLoopWith checkUncov S a pk sk hB r [] none

/-- `saltedHorsUncoveredExp S r` lifts a per-round `T`-query adversary to a
`(t + (r + 1) * T + k)`-query experiment. -/
public theorem isQueryBounded_saltedHorsUncoveredExp {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R]
    [DecidableEq Msg] [DecidableEq R] {r T : ℕ}
    (S : Msg → Fin k → Fin t)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHorsUncoveredExp S r B).IsQueryBounded (t + (r + 1) * T + k) :=
  isQueryBounded_horsExpWith true S hB

/-- `saltedHorsExp S r` lifts a per-round `T`-query adversary to a
`(t + (r + 1) * T + k)`-query experiment. -/
public theorem isQueryBounded_saltedHorsExp {Salt K R Msg State : Type} {t k : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Nonempty R]
    [DecidableEq Msg] [DecidableEq R] {r T : ℕ}
    (S : Msg → Fin k → Fin t)
    {B : HorsChallenge Salt t k K R State →
      ProbOracleComp (fun _ : Salt × Fin t × K => R) (HorsQuery Msg k K State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHorsExp S r B).IsQueryBounded (t + (r + 1) * T + k) :=
  isQueryBounded_horsExpWith false S hB

end Cslib.Crypto.AIROM.SaltedHORS
