/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import Mathlib.Tactic.Ring

/-!
# Salted Variable-Length Cascade / NMAC PRF Definitions

Defines the salted variable-length Cascade / NMAC PRF over a domain-separated random oracle
`H : Salt x ((K x M) + (K x K)) -> K`, iterating `st_{i+1} = H(a, Sum.inl (st_i, x_i))` from `k1`
over `xs : List M` (`xs.length <= L`) and finalizing with `H(a, Sum.inr (k2, st_L))`.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Bounded Block Messages -/

/-- Block messages of length at most `L` over alphabet `M`. -/
public abbrev BlockMsg (M : Type) (L : ℕ) : Type := {xs : List M // xs.length ≤ L}

/-- `Fintype` instance for bounded block messages `BlockMsg M L`. -/
public instance instFintypeBlockMsg (M : Type) [Fintype M] (L : ℕ) : Fintype (BlockMsg M L) :=
  let e : BlockMsg M L ≃ Σ ℓ : Fin (L + 1), Fin ℓ.val → M :=
    { toFun := fun m => ⟨⟨m.val.length, Nat.lt_succ_of_le m.property⟩, fun i => m.val.get i⟩
      invFun := fun p => ⟨List.ofFn p.2, by simp [Nat.le_of_lt_succ p.1.isLt]⟩
      left_inv := fun m => Subtype.ext (List.ofFn_get m.val)
      right_inv := fun ⟨⟨_, _⟩, f⟩ => by
        refine Sigma.ext (Fin.ext (by simp)) (Function.hfunext (by simp) fun i j hij => ?_)
        have hv : i.val = j.val := (Fin.heq_ext_iff (by simp)).mp hij
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact heq_of_eq (congrArg f (Fin.ext hv)) }
  Fintype.ofEquiv _ e.symm

/-! ### Salted Cascade / NMAC Evaluation -/

/-- Oracle domain for salted NMAC / Cascade: inner compression (`Sum.inl`) and outer finalization
(`Sum.inr`), both indexed by public salt `a : Salt`. -/
public abbrev OracleDom (Salt K M : Type) : Type := Salt × ((K × M) ⊕ (K × K))

/-- Pure iteration of the salted cascade state starting from `k1` over message blocks `xs`. -/
@[expose] public def cascadeState {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) : List M → K
  | [] => k1
  | x :: xs => cascadeState H a (H (a, Sum.inl (k1, x))) xs

/-- Unfold `cascadeState` on the empty message. -/
@[simp] public theorem cascadeState_nil {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) :
    cascadeState H a k1 [] = k1 :=
  rfl

/-- Unfold `cascadeState` on a cons message. -/
@[simp] public theorem cascadeState_cons {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) (x : M) (xs : List M) :
    cascadeState H a k1 (x :: xs) = cascadeState H a (H (a, Sum.inl (k1, x))) xs :=
  rfl

/-- `cascadeState` commutes with list append. -/
@[simp] public theorem cascadeState_append {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) :
    ∀ (k1 : K) (xs ys : List M),
      cascadeState H a k1 (xs ++ ys) = cascadeState H a (cascadeState H a k1 xs) ys
  | _, [], _ => rfl
  | k1, x :: xs, ys => cascadeState_append H a (H (a, Sum.inl (k1, x))) xs ys

/-- Pure evaluation of the salted variable-length Cascade / NMAC PRF. -/
@[expose] public def nmacEval {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) (k1 k2 : K) (xs : List M) : K :=
  H (a, Sum.inr (k2, cascadeState H a k1 xs))

/-- Oracle-query iteration of the salted cascade state starting from `k1`. -/
@[expose] public noncomputable def cascadeStateM {Salt K M : Type} (a : Salt) (k1 : K) :
    List M → ProbOracleComp (fun _ : OracleDom Salt K M => K) K
  | [] => pure k1
  | x :: xs => do
    let st ← ProbOracleComp.query (a, Sum.inl (k1, x))
    cascadeStateM a st xs

/-- Oracle-query evaluation of the salted variable-length Cascade / NMAC PRF. -/
@[expose] public noncomputable def nmacEvalM {Salt K M : Type} (a : Salt) (k1 k2 : K)
    (xs : List M) : ProbOracleComp (fun _ : OracleDom Salt K M => K) K := do
  let st ← cascadeStateM a k1 xs
  ProbOracleComp.query (a, Sum.inr (k2, st))

/-- `cascadeStateM` makes at most `xs.length` oracle queries. -/
public theorem isQueryBounded_cascadeStateM {Salt K M : Type} (a : Salt) :
    ∀ (k1 : K) (xs : List M), (cascadeStateM a k1 xs).IsQueryBounded xs.length
  | k1, [] => .pure k1 0
  | k1, x :: xs => by
    unfold cascadeStateM
    simpa [Nat.add_comm] using (IsQueryBounded.query (a, Sum.inl (k1, x))).bind fun st =>
      isQueryBounded_cascadeStateM a st xs

/-- `nmacEvalM` makes at most `xs.length + 1` oracle queries. -/
public theorem isQueryBounded_nmacEvalM {Salt K M : Type} (a : Salt) (k1 k2 : K) (xs : List M) :
    (nmacEvalM a k1 k2 xs).IsQueryBounded (xs.length + 1) := by
  unfold nmacEvalM
  exact (isQueryBounded_cascadeStateM a k1 xs).bind fun st =>
    IsQueryBounded.query (a, Sum.inr (k2, st))

/-- Running `cascadeStateM` against a fixed oracle `H` returns `cascadeState H`. -/
@[simp] public theorem run_cascadeStateM {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) :
    ∀ (k1 : K) (xs : List M),
      (cascadeStateM a k1 xs).run (fun q => pure (H q)) = pure (cascadeState H a k1 xs)
  | k1, [] => by simp [cascadeStateM]
  | k1, x :: xs => by simp [cascadeStateM, run_bind, run_query, run_cascadeStateM H a]

/-- Running `nmacEvalM` against a fixed oracle `H` returns `nmacEval H`. -/
@[simp] public theorem run_nmacEvalM {Salt K M : Type}
    (H : OracleDom Salt K M → K) (a : Salt) (k1 k2 : K) (xs : List M) :
    (nmacEvalM a k1 k2 xs).run (fun q => pure (H q)) = pure (nmacEval H a k1 k2 xs) := by
  simp [nmacEvalM, nmacEval, run_bind, run_query]

/-! ### Adaptive Multi-Query PRF Experiments and Games -/

/-- Adaptive `r`-query PRF interaction loop under public salt `a` and block-length cap `L`.
Each query `Sum.inl (xs, st')` with `xs.length <= L` is answered with `prf ⟨xs, h⟩`; queries
exceeding `L` blocks or the `r`-query budget terminate with `false`. -/
@[expose] public noncomputable def saltedCascadeLoop {Salt K M State : Type} (L : ℕ) (a : Salt)
    (prf : BlockMsg M L → ProbOracleComp (fun _ : OracleDom Salt K M => K) K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ℕ → Option (State × K) → ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (xs, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if h : xs.length ≤ L then
          let y ← prf ⟨xs, h⟩
          saltedCascadeLoop L a prf B r' (some (st', y))
        else
          return false

/-- Real salted Cascade / NMAC PRF experiment: sample uniform salt `a` and independent secret keys
`k1, k2`, then answer up to `q` adaptive block-list queries of length at most `L` with
`nmacEvalM a k1 k2`. -/
@[expose] public noncomputable def saltedCascadeRealExp {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (L q : ℕ)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k1 ← ProbOracleComp.sample ($ᵗ K)
  let k2 ← ProbOracleComp.sample ($ᵗ K)
  saltedCascadeLoop L a (fun m => nmacEvalM a k1 k2 m.val) B q none

/-- Ideal PRF experiment: sample uniform salt `a` and uniform random function
`f : BlockMsg M L -> K`, then answer up to `q` adaptive queries of length at most `L` with `f`. -/
@[expose] public noncomputable def saltedCascadeIdealExp {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype M] [DecidableEq M] (L q : ℕ)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (BlockMsg M L → K))
  saltedCascadeLoop L a (fun m => pure (f m)) B q none

/-- Real `AI-ROM` game for the salted variable-length Cascade / NMAC PRF. -/
@[expose] public noncomputable def saltedCascadeRealGame {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (OracleDom Salt K M) K S
      (Salt × Option (State × K)) ((List M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCascadeRealExp L q) A

/-- Ideal `AI-ROM` game for the salted variable-length Cascade / NMAC PRF. -/
@[expose] public noncomputable def saltedCascadeIdealGame {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (OracleDom Salt K M) K S
      (Salt × Option (State × K)) ((List M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCascadeIdealExp L q) A

/-- Query-count bound for `saltedCascadeLoop` when each PRF call uses at most `m` queries. -/
public theorem isQueryBounded_saltedCascadeLoop {Salt K M State : Type} {L T m : ℕ} (a : Salt)
    {prf : BlockMsg M L → ProbOracleComp (fun _ : OracleDom Salt K M => K) K}
    (hprf : ∀ x, (prf x).IsQueryBounded m)
    {B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × K)),
      (saltedCascadeLoop L a prf B r st).IsQueryBounded ((r + 1) * T + r * m)
  | 0, st => by
    unfold saltedCascadeLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact OracleComp.IsCostBounded.pure b 0
    | inl _ => exact OracleComp.IsCostBounded.pure false 0
  | r' + 1, st => by
    unfold saltedCascadeLoop
    have heq : T + (m + ((r' + 1) * T + r' * m)) = (r' + 2) * T + (r' + 1) * m := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | inl p =>
      by_cases hp : p.1.length ≤ L
      · simp only [hp, ↓reduceDIte]
        exact (hprf ⟨p.1, hp⟩).bind fun y =>
          isQueryBounded_saltedCascadeLoop a hprf hB r' (some (p.2, y))
      · simp only [hp, ↓reduceDIte]
        exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- `saltedCascadeRealExp L q` lifts a per-round `T`-query adversary to a
`((q + 1) * T + q * (L + 1))`-query program. -/
public theorem isQueryBounded_saltedCascadeRealExp {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {L q T : ℕ}
    {B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCascadeRealExp L q B).IsQueryBounded ((q + 1) * T + q * (L + 1)) := by
  unfold saltedCascadeRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k1 =>
      (IsQueryBounded.sample ($ᵗ K)).bind fun k2 =>
        isQueryBounded_saltedCascadeLoop a
          (fun m => (isQueryBounded_nmacEvalM a k1 k2 m.val).mono
            (Nat.add_le_add_right m.property 1))
          hB q none

/-- `saltedCascadeIdealExp L q` lifts a per-round `T`-query adversary to a
`((q + 1) * T)`-query program. -/
public theorem isQueryBounded_saltedCascadeIdealExp {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype M] [DecidableEq M] {L q T : ℕ}
    {B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCascadeIdealExp L q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedCascadeIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (BlockMsg M L → K))).bind fun f =>
      isQueryBounded_saltedCascadeLoop (m := 0) a (fun m => .pure (f m) 0) hB q none

/-! ### Exact Zero-Advantage Edge Case (`q = 0`) -/

/-- With `q = 0` PRF queries, `saltedCascadeRealExp` and `saltedCascadeIdealExp` induce identical
games against every oracle distribution `mu`. -/
public theorem saltedCascade_advantage_eq_zero_of_queries_zero {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype M] [DecidableEq M]
    (mu : PMF (OracleDom Salt K M → K)) (L : ℕ)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    Game.advantage (evalAgainstOracle mu (saltedCascadeRealExp L 0 B))
      (evalAgainstOracle mu (saltedCascadeIdealExp L 0 B)) = 0 := by
  have heq : evalAgainstOracle mu (saltedCascadeRealExp L 0 B) =
      evalAgainstOracle mu (saltedCascadeIdealExp L 0 B) := by
    refine congrArg (mu.bind ·) (funext fun H => ?_)
    unfold saltedCascadeRealExp saltedCascadeIdealExp saltedCascadeLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
  rw [heq, Game.advantage_self]

/-! ### Non-vacuity Witnesses -/

private example : nmacEval (fun q : OracleDom Bool (Fin 4) Bool =>
    Sum.elim (fun p => if p.2 then p.1 + 1 else p.1 + 2) (fun p => p.1 + p.2) q.2)
    false (0 : Fin 4) (1 : Fin 4) [true, false] = 0 := by simp [nmacEval, cascadeState]

private example : (nmacEvalM (Salt := Bool) (K := Fin 4) (M := Bool) false 0 1
    [true, false]).IsQueryBounded 3 := isQueryBounded_nmacEvalM _ _ _ _

private example : Game.advantage
    (evalAgainstOracle (uniformOracle (OracleDom Bool (Fin 2) Bool) (Fin 2))
      (saltedCascadeRealExp 2 0 (State := Unit) fun _ => pure (Sum.inr true)))
    (evalAgainstOracle (uniformOracle (OracleDom Bool (Fin 2) Bool) (Fin 2))
      (saltedCascadeIdealExp 2 0 (State := Unit) fun _ => pure (Sum.inr true))) = 0 :=
  saltedCascade_advantage_eq_zero_of_queries_zero _ 2 _

end Cslib.Crypto.AIROM.SaltedCascade
