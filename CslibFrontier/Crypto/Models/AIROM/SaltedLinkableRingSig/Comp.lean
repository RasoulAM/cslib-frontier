/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Defs

/-!
# Salted Linkable Ring Signatures: Oracle-Query Verification and Signing

This module provides the random-oracle-query versions of the challenge walk, verification, and
honest signing of the salted linkable ring signature from
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Defs`, proves that running them against a
fixed oracle `H` returns exactly the pure functions of `H`, and bounds their query counts.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLRSComp`: oracle programs over the salted ring-signature oracle.
* `Cslib.Crypto.AIROM.saltedLrsWalkComp`, `Cslib.Crypto.AIROM.saltedLrsVerifyComp`,
  `Cslib.Crypto.AIROM.saltedLrsSignComp`, `Cslib.Crypto.AIROM.saltedLrsSignRand`: oracle-query
  challenge walk, verification, signing, and signing with uniformly random nonce and fillers.

## Main results

* `Cslib.Crypto.AIROM.run_saltedLrsWalkComp`, `Cslib.Crypto.AIROM.run_saltedLrsVerifyComp`,
  `Cslib.Crypto.AIROM.run_saltedLrsSignComp`: running against `H` computes the pure functions.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedLrsVerifyComp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedLrsSignRand`: verification makes `2 * n` queries and
  signing at most `4 * n` queries.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp

/-- Oracle programs against the salted linkable ring signature random oracle. -/
public abbrev SaltedLRSComp (Salt Tg M G R : Type) (n : ℕ) (α : Type) : Type :=
  ProbOracleComp (fun _ : SaltedLRSDomain Salt Tg M G n => R) α

section Comp

variable {Salt K G R Tg M : Type} {n : ℕ} [NeZero n]

/-- Oracle-query challenge walk: each step queries the tag point of `ring j` and then the ring
challenge. -/
@[expose] public def saltedLrsWalkComp [Semiring K] [AddCommMonoid G] [Module K G]
    (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G) (I : G) (m : M)
    (s : Fin n → K) : Fin n → K → ℕ → SaltedLRSComp Salt Tg M G R n K
  | _, c, 0 => pure c
  | j, c, k + 1 => do
    let v ← ProbOracleComp.query (a, .inl (spec.tagImg (ring j)))
    let w ← ProbOracleComp.query
      (a, .inr (ring, I, m, s j • spec.g + c • ring j, s j • spec.toPt v + c • I))
    saltedLrsWalkComp spec a ring I m s (j + 1) (spec.toSc w) k

/-- Oracle-query verification. -/
@[expose] public def saltedLrsVerifyComp [Semiring K] [AddCommMonoid G] [Module K G]
    [DecidableEq K] (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G) (m : M)
    (σ : SaltedLRSSig K G n) : SaltedLRSComp Salt Tg M G R n Bool := do
  let c ← saltedLrsWalkComp spec a ring σ.keyImage m σ.resp 0 σ.c0 n
  pure (decide (c = σ.c0))

/-- Oracle-query honest signing at position `pi` with secret key `sk`, nonce `u`, and fillers
`r`. -/
@[expose] public def saltedLrsSignComp [Ring K] [AddCommGroup G] [Module K G]
    (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk u : K) (r : Fin n → K) : SaltedLRSComp Salt Tg M G R n (SaltedLRSSig K G n) := do
  let v ← ProbOracleComp.query (a, .inl (spec.tagImg (ring π)))
  let w ← ProbOracleComp.query
    (a, .inr (ring, sk • spec.toPt v, m, u • spec.g, u • spec.toPt v))
  let cπ ← saltedLrsWalkComp spec a ring (sk • spec.toPt v) m r (π + 1) (spec.toSc w) (n - 1)
  let s := Function.update r π (u - cπ * sk)
  let c0 ← saltedLrsWalkComp spec a ring (sk • spec.toPt v) m s (π + 1) (spec.toSc w)
    (n - 1 - π.val)
  pure ⟨sk • spec.toPt v, c0, s⟩

/-- Oracle-query honest signing with a uniform nonce and uniform filler responses. -/
@[expose] public noncomputable def saltedLrsSignRand [Ring K] [AddCommGroup G] [Module K G]
    [Fintype K] [Nonempty K] (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk : K) : SaltedLRSComp Salt Tg M G R n (SaltedLRSSig K G n) := do
  let u ← ProbOracleComp.sample ($ᵗ K)
  let r ← ProbOracleComp.sample ($ᵗ (Fin n → K))
  saltedLrsSignComp spec a ring m π sk u r

/-! ### Running Against a Fixed Oracle -/

/-- Running the oracle-query walk against `H` computes `saltedLrsWalk`. -/
public theorem run_saltedLrsWalkComp [Semiring K] [AddCommMonoid G] [Module K G]
    (spec : SaltedLRSSpec K G R Tg) (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt)
    (ring : Fin n → G) (I : G) (m : M) (s : Fin n → K) :
    ∀ (k : ℕ) (j : Fin n) (c : K),
      (saltedLrsWalkComp spec a ring I m s j c k).run (fun x => pure (H x)) =
        pure (saltedLrsWalk (saltedLrsStep spec H a ring I m s) j c k)
  | 0, _, _ => rfl
  | k + 1, j, c => by
    simp only [saltedLrsWalkComp, run_bind, run_query, pure_bind,
      run_saltedLrsWalkComp spec H a ring I m s k]
    rfl

/-- Running oracle-query verification against `H` computes `saltedLrsVerify`. -/
public theorem run_saltedLrsVerifyComp [Semiring K] [AddCommMonoid G] [Module K G]
    [DecidableEq K] (spec : SaltedLRSSpec K G R Tg) (H : SaltedLRSDomain Salt Tg M G n → R)
    (a : Salt) (ring : Fin n → G) (m : M) (σ : SaltedLRSSig K G n) :
    (saltedLrsVerifyComp spec a ring m σ).run (fun x => pure (H x)) =
      pure (saltedLrsVerify spec H a ring m σ) := by
  simp only [saltedLrsVerifyComp, run_bind, run_saltedLrsWalkComp, pure_bind, run_pure]
  rfl

/-- Running oracle-query signing against `H` computes `saltedLrsSign`. -/
public theorem run_saltedLrsSignComp [Ring K] [AddCommGroup G] [Module K G]
    (spec : SaltedLRSSpec K G R Tg) (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk u : K) (r : Fin n → K) :
    (saltedLrsSignComp spec a ring m π sk u r).run (fun x => pure (H x)) =
      pure (saltedLrsSign spec H a ring m π sk u r) := by
  simp only [saltedLrsSignComp, run_bind, run_query, pure_bind, run_saltedLrsWalkComp, run_pure]
  rfl

/-! ### Query Bounds -/

/-- The oracle-query walk makes `2 * k` queries. -/
public theorem isQueryBounded_saltedLrsWalkComp [Semiring K] [AddCommMonoid G] [Module K G]
    (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G) (I : G) (m : M)
    (s : Fin n → K) :
    ∀ (k : ℕ) (j : Fin n) (c : K),
      (saltedLrsWalkComp (M := M) spec a ring I m s j c k).IsQueryBounded (2 * k)
  | 0, _, c => .pure c 0
  | k + 1, j, c => by
    unfold saltedLrsWalkComp
    refine ((IsQueryBounded.query _).bind (m := 1 + 2 * k) fun v =>
      (IsQueryBounded.query _).bind (m := 2 * k) fun w =>
        isQueryBounded_saltedLrsWalkComp spec a ring I m s k (j + 1) (spec.toSc w)).mono ?_
    omega

/-- Oracle-query verification makes `2 * n` queries. -/
public theorem isQueryBounded_saltedLrsVerifyComp [Semiring K] [AddCommMonoid G] [Module K G]
    [DecidableEq K] (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G) (m : M)
    (σ : SaltedLRSSig K G n) :
    (saltedLrsVerifyComp spec a ring m σ).IsQueryBounded (2 * n) :=
  ((isQueryBounded_saltedLrsWalkComp spec a ring σ.keyImage m σ.resp n 0 σ.c0).bind
    (m := 0) fun c => .pure (decide (c = σ.c0)) 0).mono (by omega)

/-- Oracle-query signing makes at most `4 * n` queries. -/
public theorem isQueryBounded_saltedLrsSignComp [Ring K] [AddCommGroup G] [Module K G]
    (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk u : K) (r : Fin n → K) :
    (saltedLrsSignComp spec a ring m π sk u r).IsQueryBounded (4 * n) := by
  unfold saltedLrsSignComp
  refine ((IsQueryBounded.query _).bind fun v => (IsQueryBounded.query _).bind fun w =>
    (isQueryBounded_saltedLrsWalkComp spec a ring _ m r (n - 1) _ _).bind fun cπ =>
      (isQueryBounded_saltedLrsWalkComp spec a ring _ m _ (n - 1 - π.val) _ _).bind
        (m := 0) fun c0 => .pure _ 0).mono ?_
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  omega

/-- Oracle-query signing with random nonce and fillers makes at most `4 * n` queries. -/
public theorem isQueryBounded_saltedLrsSignRand [Ring K] [AddCommGroup G] [Module K G]
    [Fintype K] [Nonempty K] (spec : SaltedLRSSpec K G R Tg) (a : Salt) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk : K) :
    (saltedLrsSignRand spec a ring m π sk).IsQueryBounded (4 * n) := by
  unfold saltedLrsSignRand
  refine ((IsQueryBounded.sample _).bind fun u => (IsQueryBounded.sample _).bind fun r =>
    isQueryBounded_saltedLrsSignComp spec a ring m π sk u r).mono ?_
  omega

end Comp

end Cslib.Crypto.AIROM
