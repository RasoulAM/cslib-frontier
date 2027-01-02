/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Primitives.Hash.Sponge

/-!
# Salted Sponge Definitions, Oracle Programs, and Deterministic Collision Core

This module defines the salted ideal-transformation sponge construction over a rate space `R`
(with `[AddGroup R]`), capacity space `C`, and public salt space `Salt`, reusing
`Cslib.Crypto.Sponge.absorbStep` and `Cslib.Crypto.Sponge.squeeze`. It provides:

* The functional sponge `saltedSpongeHash` with public salt `a : Salt` and initial state `(0, c0)`
  (`absorbFrom f (0, c0) (pad m)`), agreeing definitionally with `Sponge.absorb` at `iv = 0`.
* Oracle-program counterparts `absorbFromM`, `squeezeM`, and `saltedSpongeHashM`, exact
  equivalence lemmas under a fixed oracle `H`, and query-count bounds.
* The salted sponge collision and random-target preimage experiments and `AI-ROM` games
  (`saltedSpongeCollisionExp`, `saltedSpongeCollisionGame`, `saltedSpongePreimageExp`,
  `saltedSpongePreimageGame`).
* A deterministic Claim 7.8 generalization ([KatzLindell2020], Section 7.3.3)
  (`badEvent_of_absorbFrom_rate_eq`) showing that any collision in the first rate output block
  between distinct nonempty block sequences from `(0, c0)` triggers a rate collision, a hit on the
  initial capacity `c0`, or a capacity collision among the evaluated inputs.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedSponge

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Sponge
open scoped NNReal Probability

/-! ### Functional Salted Sponge -/

/-- Absorb a block sequence `ms` under state transformation `f` starting from initial state
`iv : R x C`, reusing `Cslib.Crypto.Sponge.absorbStep`. -/
@[expose] def absorbFrom {R C : Type} [AddGroup R] (f : R × C → R × C) (iv : R × C)
    (ms : List R) : R × C :=
  ms.foldl (absorbStep f) iv

@[simp]
theorem absorbFrom_nil {R C : Type} [AddGroup R] (f : R × C → R × C) (iv : R × C) :
    absorbFrom f iv [] = iv := rfl

@[simp]
theorem absorbFrom_cons {R C : Type} [AddGroup R] (f : R × C → R × C) (iv : R × C)
    (m : R) (ms : List R) :
    absorbFrom f iv (m :: ms) = absorbFrom f (f (iv.1 + m, iv.2)) ms := rfl

theorem absorbFrom_append {R C : Type} [AddGroup R] (f : R × C → R × C) (iv : R × C)
    (a b : List R) :
    absorbFrom f iv (a ++ b) = absorbFrom f (absorbFrom f iv a) b := by
  simp [absorbFrom, List.foldl_append]

@[simp]
theorem absorbFrom_concat {R C : Type} [AddGroup R] (f : R × C → R × C) (iv : R × C)
    (a : List R) (m : R) :
    absorbFrom f iv (a ++ [m]) = f ((absorbFrom f iv a).1 + m, (absorbFrom f iv a).2) := by
  simp [absorbFrom_append]

/-- Salted sponge hash of `m` under oracle `H : Salt x (R x C) -> R x C`, public salt `a`,
public initial capacity `c0`, padding `pad`, and `k` squeezing rate blocks. -/
@[expose] def saltedSpongeHash {Salt R C M : Type} [AddGroup R]
    (H : Salt × (R × C) → R × C) (a : Salt) (c0 : C) (pad : M → List R) (k : ℕ) (m : M) :
    List R :=
  squeeze (fun x => H (a, x)) Prod.fst k (absorbFrom (fun x => H (a, x)) (0, c0) (pad m))

theorem length_saltedSpongeHash {Salt R C M : Type} [AddGroup R]
    (H : Salt × (R × C) → R × C) (a : Salt) (c0 : C) (pad : M → List R) (k : ℕ) (m : M) :
    (saltedSpongeHash H a c0 pad k m).length = k :=
  length_squeeze _ _ _ _

/-! ### Oracle-Program Salted Sponge -/

/-- Oracle program absorbing `ms` under salt `a` from initial state `st`. -/
@[expose] noncomputable def absorbFromM {Salt R C : Type} [AddGroup R] (a : Salt) :
    R × C → List R → ProbOracleComp (fun _ : Salt × (R × C) => R × C) (R × C)
  | st, [] => pure st
  | st, m :: ms => do
    let st' ← ProbOracleComp.query (a, (st.1 + m, st.2))
    absorbFromM a st' ms

/-- Oracle program squeezing `k` rate blocks under salt `a` from state `st`.
For `k + 1` output blocks, this makes exactly `k` oracle queries. -/
@[expose] noncomputable def squeezeM {Salt R C : Type} (a : Salt) :
    ℕ → R × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) (List R)
  | 0, _ => pure []
  | 1, st => pure [st.1]
  | k + 2, st => do
    let st' ← ProbOracleComp.query (a, st)
    let rest ← squeezeM a (k + 1) st'
    return st.1 :: rest

/-- Oracle program computing the salted sponge hash with `k` squeezing rate blocks. -/
@[expose] noncomputable def saltedSpongeHashM {Salt R C M : Type} [AddGroup R]
    (a : Salt) (c0 : C) (pad : M → List R) (k : ℕ) (m : M) :
    ProbOracleComp (fun _ : Salt × (R × C) => R × C) (List R) := do
  let st ← absorbFromM a (0, c0) (pad m)
  squeezeM a k st

theorem run_absorbFromM {Salt R C : Type} [AddGroup R] (H : Salt × (R × C) → R × C) (a : Salt) :
    ∀ (st : R × C) (ms : List R),
      (absorbFromM a st ms).run (fun x => pure (H x)) =
        pure (absorbFrom (fun x => H (a, x)) st ms)
  | st, [] => by simp [absorbFromM, absorbFrom]
  | st, m :: ms => by
    simp [absorbFromM, absorbFrom, absorbStep, run_bind, run_query, run_absorbFromM H a _ ms]

theorem run_squeezeM {Salt R C : Type} (H : Salt × (R × C) → R × C) (a : Salt) :
    ∀ (k : ℕ) (st : R × C),
      (squeezeM a k st).run (fun x => pure (H x)) =
        pure (squeeze (fun x => H (a, x)) Prod.fst k st)
  | 0, _ => by simp [squeezeM, squeeze]
  | 1, _ => by simp [squeezeM, squeeze]
  | k + 2, st => by
    simp [squeezeM, squeeze, run_bind, run_query, run_squeezeM H a (k + 1) _]

theorem run_saltedSpongeHashM {Salt R C M : Type} [AddGroup R]
    (H : Salt × (R × C) → R × C) (a : Salt) (c0 : C) (pad : M → List R) (k : ℕ) (m : M) :
    (saltedSpongeHashM a c0 pad k m).run (fun x => pure (H x)) =
      pure (saltedSpongeHash H a c0 pad k m) := by
  simp [saltedSpongeHashM, saltedSpongeHash, run_bind, run_absorbFromM, run_squeezeM]

theorem isQueryBounded_absorbFromM {Salt R C : Type} [AddGroup R] (a : Salt) :
    ∀ (st : R × C) (ms : List R), (absorbFromM a st ms).IsQueryBounded ms.length
  | st, [] => .pure st 0
  | st, m :: ms => by
    unfold absorbFromM
    refine ((IsQueryBounded.query (a, (st.1 + m, st.2))).bind fun st' =>
      isQueryBounded_absorbFromM a st' ms).mono ?_
    simp [add_comm]

theorem isQueryBounded_squeezeM {Salt R C : Type} (a : Salt) :
    ∀ (k : ℕ) (st : R × C), (squeezeM a (k + 1) st).IsQueryBounded k
  | 0, st => .pure [st.1] 0
  | k + 1, st => by
    unfold squeezeM
    refine ((IsQueryBounded.query (a, st)).bind fun st' =>
      (isQueryBounded_squeezeM a k st').bind fun rest =>
        .pure (st.1 :: rest) 0).mono ?_
    omega

theorem isQueryBounded_saltedSpongeHashM {Salt R C M : Type} [AddGroup R]
    (a : Salt) (c0 : C) (pad : M → List R) {L : ℕ} (k : ℕ) {m : M} (hlen : (pad m).length ≤ L) :
    (saltedSpongeHashM a c0 pad (k + 1) m).IsQueryBounded (L + k) := by
  unfold saltedSpongeHashM
  exact (((isQueryBounded_absorbFromM a (0, c0) (pad m)).mono hlen).bind fun st =>
    isQueryBounded_squeezeM a k st)

/-! ### Collision and Preimage Experiments and `AI-ROM` Games -/

/-- Collision verification for salt `a` and initial capacity `c0` with `k + 1` squeezing blocks
and maximum padded length `L`. -/
@[expose] noncomputable def spongeCollCheck {Salt R C M : Type}
    [AddGroup R] [DecidableEq M] [DecidableEq R]
    (pad : M → List R) (L k : ℕ) (a : Salt) (c0 : C)
    (p : ProbOracleComp (fun _ : Salt × (R × C) => R × C) (M × M)) :
    ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool := do
  let ms ← p
  if ms.1 ≠ ms.2 ∧ (pad ms.1).length ≤ L ∧ (pad ms.2).length ≤ L then
    let y1 ← saltedSpongeHashM a c0 pad (k + 1) ms.1
    let y2 ← saltedSpongeHashM a c0 pad (k + 1) ms.2
    return decide (y1 = y2)
  else
    return false

/-- Salted sponge collision experiment: sample uniform `(a, c0)` in `Salt x C`, run `B (a, c0)`,
and check that it outputs distinct messages of padded length `<= L` with identical `(k + 1)`-block
salted sponge hashes. -/
@[expose] noncomputable def saltedSpongeCollisionExp {Salt R C M : Type}
    [Fintype Salt] [Nonempty Salt] [AddGroup R] [Fintype C] [Nonempty C]
    [DecidableEq M] [DecidableEq R] (pad : M → List R) (L k : ℕ)
    (B : Salt × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) (M × M)) :
    ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let c0 ← ProbOracleComp.sample ($ᵗ C)
  spongeCollCheck pad L k a c0 (B (a, c0))

/-- The `AI-ROM` salted sponge collision game. -/
@[expose] noncomputable def saltedSpongeCollisionGame {Salt R C M : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddGroup R] [Fintype R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq M]
    (pad : M → List R) (L k : ℕ) {S : ℕ}
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C) (M × M)) : Game :=
  airomGame (saltedSpongeCollisionExp pad L k) A

/-- `saltedSpongeCollisionExp` turns a `T`-query adversary into a `(T + 2 * (L + k))`-query
experiment. -/
theorem isQueryBounded_saltedSpongeCollisionExp {Salt R C M : Type}
    [Fintype Salt] [Nonempty Salt] [AddGroup R] [Fintype C] [Nonempty C]
    [DecidableEq M] [DecidableEq R] (pad : M → List R) (L k : ℕ) {T : ℕ}
    {B : Salt × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) (M × M)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSpongeCollisionExp pad L k B).IsQueryBounded (T + 2 * (L + k)) := by
  unfold saltedSpongeCollisionExp spongeCollCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ C)).bind fun c0 =>
      (hB (a, c0)).bind (m := 2 * (L + k)) fun ms => ?_).mono (by omega)
  split_ifs with h
  · refine ((isQueryBounded_saltedSpongeHashM a c0 pad k h.2.1).bind fun _ =>
      (isQueryBounded_saltedSpongeHashM a c0 pad k h.2.2).bind fun _ => .pure _ 0).mono (by omega)
  · exact .pure false (2 * (L + k))

/-- Preimage verification for salt `a`, initial capacity `c0`, and target `y : Fin (k + 1) -> R`. -/
@[expose] noncomputable def spongePreimageCheck {Salt R C M : Type}
    [AddGroup R] [DecidableEq R]
    (pad : M → List R) (L k : ℕ) (a : Salt) (c0 : C) (y : Fin (k + 1) → R)
    (p : ProbOracleComp (fun _ : Salt × (R × C) => R × C) M) :
    ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool := do
  let m ← p
  if (pad m).length ≤ L then
    let y' ← saltedSpongeHashM a c0 pad (k + 1) m
    return decide (y' = List.ofFn y)
  else
    return false

/-- Salted sponge random-target preimage experiment: sample uniform `a`, `c0`, and target `y`,
run `B (a, c0, y)`, and accept iff its output hashes to `List.ofFn y` within padded length `L`. -/
@[expose] noncomputable def saltedSpongePreimageExp {Salt R C M : Type}
    [Fintype Salt] [Nonempty Salt] [AddGroup R] [Fintype R] [DecidableEq R]
    [Fintype C] [Nonempty C] (pad : M → List R) (L k : ℕ)
    (B : Salt × C × (Fin (k + 1) → R) → ProbOracleComp (fun _ : Salt × (R × C) => R × C) M) :
    ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let c0 ← ProbOracleComp.sample ($ᵗ C)
  let y ← ProbOracleComp.sample ($ᵗ (Fin (k + 1) → R))
  spongePreimageCheck pad L k a c0 y (B (a, c0, y))

/-- The `AI-ROM` salted sponge random-target preimage game. -/
@[expose] noncomputable def saltedSpongePreimageGame {Salt R C M : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddGroup R] [Fintype R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (L k : ℕ) {S : ℕ}
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C × (Fin (k + 1) → R)) M) : Game :=
  airomGame (saltedSpongePreimageExp pad L k) A

/-- `saltedSpongePreimageExp` turns a `T`-query adversary into a `(T + (L + k))`-query
experiment. -/
theorem isQueryBounded_saltedSpongePreimageExp {Salt R C M : Type}
    [Fintype Salt] [Nonempty Salt] [AddGroup R] [Fintype R] [DecidableEq R]
    [Fintype C] [Nonempty C] (pad : M → List R) (L k : ℕ) {T : ℕ}
    {B : Salt × C × (Fin (k + 1) → R) → ProbOracleComp (fun _ : Salt × (R × C) => R × C) M}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSpongePreimageExp pad L k B).IsQueryBounded (T + (L + k)) := by
  unfold saltedSpongePreimageExp spongePreimageCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ C)).bind fun c0 =>
      (IsQueryBounded.sample ($ᵗ (Fin (k + 1) → R))).bind fun y =>
        (hB (a, c0, y)).bind (m := L + k) fun m => ?_).mono (by omega)
  split_ifs with h
  · exact (isQueryBounded_saltedSpongeHashM a c0 pad k h).bind fun _ => .pure _ 0
  · exact .pure false (L + k)

/-! ### Deterministic Generalized Claim 7.8 for `absorbFrom` -/

/-- `x` is one of the transformation inputs evaluated while absorbing `ms` from `iv`. -/
@[expose] def IsInputFrom {R C : Type} [AddGroup R] (f : R × C → R × C) (iv : R × C)
    (ms : List R) (x : R × C) : Prop :=
  ∃ a m b, ms = a ++ m :: b ∧ x = ((absorbFrom f iv a).1 + m, (absorbFrom f iv a).2)

theorem IsInputFrom.head {R C : Type} [AddGroup R] {f : R × C → R × C} {iv : R × C}
    (m : R) (ms : List R) : IsInputFrom f iv (m :: ms) (iv.1 + m, iv.2) :=
  ⟨[], m, ms, rfl, rfl⟩

theorem IsInputFrom.tail {R C : Type} [AddGroup R] {f : R × C → R × C} {iv : R × C}
    {m : R} {ms : List R} {x : R × C} (hx : IsInputFrom f (f (iv.1 + m, iv.2)) ms x) :
    IsInputFrom f iv (m :: ms) x := by
  obtain ⟨a, m', b, rfl, rfl⟩ := hx
  exact ⟨m :: a, m', b, rfl, rfl⟩

/-- **Generalized Claim 7.8 for `absorbFrom (0, c0)`** ([KatzLindell2020], Section 7.3.3). If two
distinct nonempty block sequences produce the same rate part after absorbing from `(0, c0)`, then
among the inputs evaluated while absorbing them either two distinct inputs collide in rate, some
input outputs capacity `c0`, or two distinct inputs collide in capacity. -/
theorem badEvent_of_absorbFrom_rate_eq {R C : Type} [AddGroup R]
    (f : R × C → R × C) (c0 : C) {ms ms' : List R}
    (hne : ms ≠ []) (hne' : ms' ≠ []) (hdiff : ms ≠ ms')
    (heq : (absorbFrom f (0, c0) ms).1 = (absorbFrom f (0, c0) ms').1) :
    (∃ x x', (IsInputFrom f (0, c0) ms x ∨ IsInputFrom f (0, c0) ms' x) ∧
      (IsInputFrom f (0, c0) ms x' ∨ IsInputFrom f (0, c0) ms' x') ∧
      x ≠ x' ∧ ((f x).1 = (f x').1 ∨ (f x).2 = (f x').2)) ∨
    (∃ x, (IsInputFrom f (0, c0) ms x ∨ IsInputFrom f (0, c0) ms' x) ∧ (f x).2 = c0) := by
  let : Zero C := ⟨c0⟩
  rcases Sponge.badEvent_of_out_eq f Prod.fst hne hne' hdiff heq with
    ⟨x, x', hx, hx', hxx', hcol⟩ | ⟨x, hx, h0⟩ | ⟨x, x', hx, hx', hxx', hcol⟩
  · exact Or.inl ⟨x, x', hx, hx', hxx', Or.inl hcol⟩
  · exact Or.inr ⟨x, hx, h0⟩
  · exact Or.inl ⟨x, x', hx, hx', hxx', Or.inr hcol⟩

end Cslib.Crypto.AIROM.SaltedSponge
