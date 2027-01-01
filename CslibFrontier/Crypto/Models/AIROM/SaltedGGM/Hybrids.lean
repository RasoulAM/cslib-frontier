/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Completions
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Hybrid Infrastructure for Salted GGM Tree PRF Bounds

Internal helper module supplying bit-string prefix/suffix splitting and lazy prefix-table
hybrid loops for `CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Engine`.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Bit-String Splitting Helpers -/

private def prefixBits {d : ℕ} (i : ℕ) (hi : i ≤ d) (x : BitString d) : BitString i :=
  fun m => x ⟨m.val, lt_of_lt_of_le m.isLt hi⟩

private def midBit {d : ℕ} (i : ℕ) (hi : i < d) (x : BitString d) : Bool :=
  x ⟨i, hi⟩

private def suffixBits {d : ℕ} (i : ℕ) (hi : i ≤ d) (x : BitString d) : BitString (d - i) :=
  fun m => x ⟨i + m.val, by omega⟩

private def snocBitsEquiv (i : ℕ) : BitString i × Bool ≃ BitString (i + 1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Bool)

private theorem prefixBits_succ {d i : ℕ} (hi : i < d) (x : BitString d) :
    prefixBits (i + 1) hi x = snocBitsEquiv i (prefixBits i hi.le x, midBit i hi x) := by
  funext m
  refine Fin.lastCases ?_ ?_ m
  · simp [prefixBits, midBit, snocBitsEquiv]
  · intro j
    simp [prefixBits, snocBitsEquiv, Fin.snoc_castSucc]

private theorem ggmEval_cast {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt)
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (u : Seed) (x : BitString d₁) :
    ggmEval H a u (x ∘ Fin.cast h.symm) = ggmEval H a u x := by
  subst h
  rfl

private theorem ggmEval_suffix_step {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt)
    {d i : ℕ} (hi : i < d) (u : Seed) (x : BitString d) :
    ggmEval H a u (suffixBits i hi.le x) =
      ggmEval H a (H (a, midBit i hi x, u)) (suffixBits (i + 1) hi x) := by
  have heq : d - i = (d - (i + 1)) + 1 := by omega
  let x' : BitString ((d - (i + 1)) + 1) := fun m => x ⟨i + m.val, by omega⟩
  have h1 : suffixBits i hi.le x = x' ∘ Fin.cast heq := rfl
  rw [h1, ggmEval_cast H a heq.symm u x', ggmEval_succ]
  have htail : Fin.tail x' = suffixBits (i + 1) hi x := by
    funext m
    change x ⟨i + (m.val + 1), _⟩ = x ⟨i + 1 + m.val, _⟩
    congr 1
    exact Fin.ext (by dsimp; omega)
  rw [show x' 0 = midBit i hi x from rfl, htail]

private theorem ggmEval_suffix_zero {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt)
    {d : ℕ} (u : Seed) (x : BitString d) :
    ggmEval H a u (suffixBits 0 (Nat.zero_le d) x) = ggmEval H a u x := by
  have h : d - 0 = d := Nat.sub_zero d
  have h1 : suffixBits 0 (Nat.zero_le d) x = x ∘ Fin.cast h := by
    funext m
    change x ⟨0 + m.val, _⟩ = x ⟨m.val, _⟩
    congr 1
    exact Fin.ext (by dsimp; omega)
  rw [h1, ggmEval_cast H a h.symm u x]

private theorem ggmEval_suffix_depth {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt)
    {d : ℕ} (u : Seed) (x : BitString d) :
    ggmEval H a u (suffixBits d le_rfl x) = u := by
  have h : d - d = 0 := Nat.sub_self d
  rw [← ggmEval_cast H a h u (suffixBits d le_rfl x)]
  rfl

/-! ### Lazy Prefix-Table Hybrid Loops and Equivalences -/

section Hybrids

variable {Salt Seed State : Type} [Fintype Seed] [Nonempty Seed]

/-- Lazy level-`i` hybrid loop caching one uniform seed per queried `i`-bit prefix. -/
public noncomputable def ggmLevelLoop {d : ℕ} (a : Salt) (i : ℕ) (hi : i ≤ d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    (BitString i → Option Seed) → ℕ → Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool
  | c, r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (x, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let p := prefixBits i hi x
        let s := suffixBits i hi x
        match c p with
        | some u =>
          let y ← ggmEvalM a u s
          ggmLevelLoop a i hi B c r' (some (st', y))
        | none =>
          let u ← ProbOracleComp.sample ($ᵗ Seed)
          let y ← ggmEvalM a u s
          ggmLevelLoop a i hi B (Function.update c p (some u)) r' (some (st', y))

private noncomputable def ggmPairFullLoop {d : ℕ} (a : Salt) (i : ℕ) (hi : i < d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    (BitString i → Option (Seed × Seed)) → ℕ → Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool
  | c, r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (x, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let p := prefixBits i hi.le x
        let b := midBit i hi x
        let s := suffixBits (i + 1) hi x
        match c p with
        | some pair =>
          let y ← ggmEvalM a (if b then pair.2 else pair.1) s
          ggmPairFullLoop a i hi B c r' (some (st', y))
        | none =>
          let w0 ← ProbOracleComp.sample ($ᵗ Seed)
          let w1 ← ProbOracleComp.sample ($ᵗ Seed)
          let y ← ggmEvalM a (if b then w1 else w0) s
          ggmPairFullLoop a i hi B (Function.update c p (some (w0, w1))) r' (some (st', y))

private noncomputable def ggmStepPair (a : Salt) (j k : ℕ) (mode : Option (Seed × Seed)) :
    ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) (Seed × Seed) :=
  if k < j then do
    let w0 ← ProbOracleComp.sample ($ᵗ Seed)
    let w1 ← ProbOracleComp.sample ($ᵗ Seed)
    pure (w0, w1)
  else
    match mode with
    | some mv => if k = j then pure mv else do
        let u ← ProbOracleComp.sample ($ᵗ Seed)
        let w0 ← ProbOracleComp.query (a, false, u)
        let w1 ← ProbOracleComp.query (a, true, u)
        pure (w0, w1)
    | none => do
        let u ← ProbOracleComp.sample ($ᵗ Seed)
        let w0 ← ProbOracleComp.query (a, false, u)
        let w1 ← ProbOracleComp.query (a, true, u)
        pure (w0, w1)

/-- Query-by-query hybrid loop at level `i` switching the `j`-th newly queried `i`-bit prefix
from `H`-expansion to an independent uniform seed pair. -/
public noncomputable def ggmStepLoop {d : ℕ} (a : Salt) (i : ℕ) (hi : i < d) (j : ℕ)
    (mode : Option (Seed × Seed))
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ℕ → (BitString i → Option (Seed × Seed)) → ℕ → Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool
  | k, c, r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (x, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let p := prefixBits i hi.le x
        let b := midBit i hi x
        let s := suffixBits (i + 1) hi x
        match c p with
        | some pair =>
          let y ← ggmEvalM a (if b then pair.2 else pair.1) s
          ggmStepLoop a i hi j mode B k c r' (some (st', y))
        | none =>
          let pair ← ggmStepPair a j k mode
          let y ← ggmEvalM a (if b then pair.2 else pair.1) s
          ggmStepLoop a i hi j mode B (k + 1) (Function.update c p (some pair)) r'
            (some (st', y))

private theorem ggmStepPair_gt_eq (a : Salt) {j j' k : ℕ}
    (mode mode' : Option (Seed × Seed))
    (hj : j < k ∨ (j = k ∧ mode = none)) (hj' : j' < k) :
    ggmStepPair a j k mode = ggmStepPair a j' k mode' := by
  have h1 : ¬ k < j := by omega
  have h2 : ¬ k < j' := by omega
  have h4 : k ≠ j' := by omega
  rcases hj with hj | ⟨rfl, rfl⟩
  · have h3 : k ≠ j := by omega
    cases mode <;> cases mode' <;> simp [ggmStepPair, h1, h2, h3, h4]
  · cases mode' <;> simp [ggmStepPair, h2, h4]

private theorem ggmStepLoop_gt_eq {d : ℕ} (a : Salt) (i : ℕ) (hi : i < d)
    {j j' : ℕ} {mode mode' : Option (Seed × Seed)}
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r k : ℕ) (_hj : j < k ∨ (j = k ∧ mode = none)) (_hj' : j' < k)
      (c : BitString i → Option (Seed × Seed)) (st : Option (State × Seed)),
      ggmStepLoop a i hi j mode B k c r st = ggmStepLoop a i hi j' mode' B k c r st
  | 0, _, _, _, _, _ => by
    unfold ggmStepLoop
    rfl
  | r' + 1, k, hj, hj', c, st => by
    unfold ggmStepLoop
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl q =>
      dsimp only
      cases hc : c (prefixBits i hi.le q.1) with
      | some pair =>
        dsimp only
        exact congrArg (Bind.bind _) (funext fun y =>
          ggmStepLoop_gt_eq a i hi B r' k hj hj' c (some (q.2, y)))
      | none =>
        dsimp only
        rw [ggmStepPair_gt_eq a mode mode' hj hj']
        exact congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            ggmStepLoop_gt_eq a i hi B r' (k + 1)
              (Or.inl (by rcases hj with h | ⟨rfl, _⟩ <;> omega))
              (Nat.lt_trans hj' (Nat.lt_succ_self k)) _ _))

private theorem isQueryBounded_ggmStepPair (a : Salt) (j k : ℕ) (mode : Option (Seed × Seed)) :
    (ggmStepPair a j k mode).IsQueryBounded 2 := by
  unfold ggmStepPair
  by_cases hlt : k < j
  · simp only [hlt, ↓reduceIte]
    exact (IsQueryBounded.sample _).bind fun _ =>
      (IsQueryBounded.sample _).bind fun _ => OracleComp.IsCostBounded.pure _ 2
  · simp only [hlt, ↓reduceIte]
    cases mode with
    | some mv =>
      by_cases heq : k = j
      · simp only [heq, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure mv 2
      · simp only [heq, ↓reduceIte]
        exact (IsQueryBounded.sample _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ =>
            (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    | none =>
      exact (IsQueryBounded.sample _).bind fun _ =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Query-count bound for `ggmStepLoop`: at most `(r + 1) * T + r * (d + 1)` queries. -/
public theorem isQueryBounded_ggmStepLoop {d T : ℕ} (a : Salt) (i : ℕ) (hi : i < d) (j : ℕ)
    (mode : Option (Seed × Seed))
    {B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (k : ℕ) (c : BitString i → Option (Seed × Seed)) (r : ℕ) (st : Option (State × Seed)),
      (ggmStepLoop a i hi j mode B k c r st).IsQueryBounded ((r + 1) * T + r * (d + 1))
  | _, _, 0, st => by
    unfold ggmStepLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact OracleComp.IsCostBounded.pure b 0
    | inl _ => exact OracleComp.IsCostBounded.pure false 0
  | k, c, r' + 1, st => by
    unfold ggmStepLoop
    have heq : T + (2 + ((d - (i + 1)) + ((r' + 1) * T + r' * (d + 1)))) ≤
        (r' + 2) * T + (r' + 1) * (d + 1) := by
      have : 2 + (d - (i + 1)) ≤ d + 1 := by omega
      nlinarith
    refine ((hB (a, st)).bind fun resp => ?_).mono heq
    cases resp with
    | inr b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | inl p =>
      dsimp only
      cases hc : c (prefixBits i hi.le p.1) with
      | some pair =>
        dsimp only
        refine ((isQueryBounded_ggmEvalM a _ (suffixBits (i + 1) hi p.1)).bind fun y =>
          isQueryBounded_ggmStepLoop a i hi j mode hB k c r' (some (p.2, y))).mono ?_
        have : d - (i + 1) ≤ d + 1 := by omega
        linarith
      | none =>
        dsimp only
        refine ((isQueryBounded_ggmStepPair a j k mode).bind fun _ =>
          (isQueryBounded_ggmEvalM a _ (suffixBits (i + 1) hi p.1)).bind fun y =>
            isQueryBounded_ggmStepLoop a i hi j mode hB (k + 1) _ r' (some (p.2, y))).mono ?_
        have : 2 + (d - (i + 1)) ≤ d + 1 := by omega
        linarith

private theorem eval_ggmLevelLoop_eq_eager
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i ≤ d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r : ℕ) (m : BitString i → Option Seed) (st : Option (State × Seed)),
      ProbComp.eval ((ggmLevelLoop a i hi B m r st).run fun q => pure (H q)) =
        (completeMap m).bind fun f =>
          ProbComp.eval ((saltedGgmLoop a (fun x =>
            pure (ggmEval H a (f (prefixBits i hi x)) (suffixBits i hi x))) B r st).run
              fun q => pure (H q))
  | 0, m, st => by
    unfold ggmLevelLoop saltedGgmLoop
    exact (PMF.bind_const (completeMap m) _).symm
  | r' + 1, m, st => by
    unfold ggmLevelLoop saltedGgmLoop
    simp only [run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => simp [PMF.bind_const]
    | inl q =>
      dsimp only
      set p := prefixBits i hi q.1
      set s := suffixBits i hi q.1
      cases hm : m p with
      | some u =>
        have hsupp : ∀ f ∈ (completeMap m).support, f p = u := fun f hf =>
          completeMap_support_of_some m p u hm hf
        simp only [run_bind, run_ggmEvalM, pure_bind, eval_ggmLevelLoop_eq_eager H a i hi B r' m]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
        have hfp : f (prefixBits i hi q.1) = u := hsupp f hf
        rw [hfp]
      | none =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
          run_ggmEvalM, pure_bind]
        conv_rhs => rw [← completeMap_bind_update_none m hm]
        rw [PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun u => ?_)
        rw [eval_ggmLevelLoop_eq_eager H a i hi B r' (Function.update m p (some u))]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
        have hfp : f (prefixBits i hi q.1) = u :=
          completeMap_support_of_some (Function.update m p (some u)) p u (by simp) hf
        rw [hfp]

/-- Level `0` of `ggmLevelLoop` matches `saltedGgmRealExp`. -/
public theorem eval_ggmLevelLoop_zero
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ}
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) (q : ℕ) :
    ProbComp.eval ((ggmLevelLoop a 0 (Nat.zero_le d) B (fun _ => none) q none).run
        fun x => pure (H x)) =
      (PMF.uniformOfFintype Seed).bind fun k =>
        ProbComp.eval ((saltedGgmLoop a (ggmEvalM a k) B q none).run fun x => pure (H x)) := by
  rw [eval_ggmLevelLoop_eq_eager H a 0 (Nat.zero_le d) B q (fun _ => none) none, completeMap_none]
  have hmap : (PMF.uniformOfFintype (BitString 0 → Seed)).map (fun f => f default) =
      PMF.uniformOfFintype Seed := by
    have h := Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (BitString 0) Seed)
    rw [show (fun f : BitString 0 → Seed => f default) = (Equiv.funUnique (BitString 0) Seed) from
      funext fun f => congrArg f (Subsingleton.elim _ _)]
    exact h
  rw [← hmap, PMF.bind_map]
  refine congrArg ((PMF.uniformOfFintype (BitString 0 → Seed)).bind ·) (funext fun f => ?_)
  have hloop := run_saltedGgmLoop_congr H a
    (prf₁ := fun x => pure (ggmEval H a (f (prefixBits 0 (Nat.zero_le d) x))
      (suffixBits 0 (Nat.zero_le d) x)))
    (prf₂ := ggmEvalM a (f default))
    (fun x => by
      rw [run_pure, run_ggmEvalM, ggmEval_suffix_zero,
        congrArg f (Subsingleton.elim (prefixBits 0 (Nat.zero_le d) x) default)]) B q none
  exact congrArg ProbComp.eval hloop

/-- Level `d` of `ggmLevelLoop` matches `saltedGgmIdealExp`. -/
public theorem eval_ggmLevelLoop_depth
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ}
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) (q : ℕ) :
    ProbComp.eval ((ggmLevelLoop a d le_rfl B (fun _ => none) q none).run
        fun x => pure (H x)) =
      (PMF.uniformOfFintype (BitString d → Seed)).bind fun f =>
        ProbComp.eval ((saltedGgmLoop a (fun x => pure (f x)) B q none).run
          fun x => pure (H x)) := by
  rw [eval_ggmLevelLoop_eq_eager H a d le_rfl B q (fun _ => none) none, completeMap_none]
  refine congrArg ((PMF.uniformOfFintype (BitString d → Seed)).bind ·) (funext fun f => ?_)
  have hloop := run_saltedGgmLoop_congr H a
    (prf₁ := fun x => pure (ggmEval H a (f (prefixBits d le_rfl x)) (suffixBits d le_rfl x)))
    (prf₂ := fun x => pure (f x))
    (fun x => by
      rw [run_pure, run_pure, ggmEval_suffix_depth]
      rfl) B q none
  exact congrArg ProbComp.eval hloop

/-- `ggmStepLoop` at `j = 0, mode = none` matches `ggmLevelLoop i`. -/
public theorem eval_ggmStepLoop_zero_eq_level
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i < d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r k : ℕ) (c : BitString i → Option Seed) (st : Option (State × Seed)),
      ProbComp.eval ((ggmStepLoop a i hi 0 none B k
          (fun p => (c p).map fun u => (H (a, false, u), H (a, true, u))) r st).run
          fun x => pure (H x)) =
        ProbComp.eval ((ggmLevelLoop a i hi.le B c r st).run fun x => pure (H x))
  | 0, _, _, _ => by
    unfold ggmStepLoop ggmLevelLoop
    rfl
  | r' + 1, k, c, st => by
    unfold ggmStepLoop ggmLevelLoop
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl q =>
      dsimp only
      set p := prefixBits i hi.le q.1
      set b := midBit i hi q.1
      set s := suffixBits (i + 1) hi q.1
      cases hc : c p with
      | some u =>
        have hpair : (if b then H (a, true, u) else H (a, false, u)) = H (a, b, u) := by
          cases b <;> rfl
        simp only [Option.map_some, hpair, run_bind, run_ggmEvalM, pure_bind,
          ggmEval_suffix_step H a hi u q.1]
        exact eval_ggmStepLoop_zero_eq_level H a i hi B r' k c _
      | none =>
        simp only [Option.map_none, ggmStepPair, Nat.not_lt_zero, ↓reduceIte, run_bind,
          run_sample, run_query, run_pure, run_ggmEvalM, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        congr 1
        funext u
        have hpair : (if b then H (a, true, u) else H (a, false, u)) = H (a, b, u) := by
          cases b <;> rfl
        simp only [hpair, ggmEval_suffix_step H a hi u q.1]
        have heq := eval_ggmStepLoop_zero_eq_level H a i hi B r' (k + 1)
          (Function.update c p (some u)) (some (q.2, ggmEval H a (H (a, b, u)) s))
        rw [show (fun p' => (Function.update c p (some u) p').map
            fun u => (H (a, false, u), H (a, true, u))) =
            Function.update (fun p' => (c p').map fun u => (H (a, false, u), H (a, true, u))) p
              (some (H (a, false, u), H (a, true, u))) by
          funext p'
          by_cases hp' : p' = p <;> simp [hp']] at heq
        exact heq

private theorem eval_ggmStepLoop_full_eq_pairFull
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i < d) (j : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r k : ℕ) (_hkr : k + r ≤ j) (c : BitString i → Option (Seed × Seed))
      (st : Option (State × Seed)),
      ProbComp.eval ((ggmStepLoop a i hi j none B k c r st).run fun x => pure (H x)) =
        ProbComp.eval ((ggmPairFullLoop a i hi B c r st).run fun x => pure (H x))
  | 0, _, _, _, _ => by
    unfold ggmStepLoop ggmPairFullLoop
    rfl
  | r' + 1, k, hkr, c, st => by
    unfold ggmStepLoop ggmPairFullLoop
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl q =>
      dsimp only
      cases hc : c (prefixBits i hi.le q.1) with
      | some _ =>
        simp only [run_bind, run_ggmEvalM, pure_bind]
        exact eval_ggmStepLoop_full_eq_pairFull H a i hi j B r' k (by omega) c _
      | none =>
        have hlt : k < j := by omega
        simp only [ggmStepPair, hlt, ↓reduceIte, run_bind, run_sample, run_pure, run_ggmEvalM,
          pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind]
        congr 1
        funext _
        congr 1
        funext _
        exact eval_ggmStepLoop_full_eq_pairFull H a i hi j B r' (k + 1) (by omega) _ _

omit [Fintype Seed] [Nonempty Seed] in
private theorem optLookup_update_eq {i : ℕ} (m : BitString i → Option Seed × Option Seed)
    (p : BitString i) (b : Bool) (v : Seed) :
    Function.update (fun x' => let pb := (snocBitsEquiv i).symm x'; getOpt (m pb.1) pb.2)
      (snocBitsEquiv i (p, b)) (some v) =
    fun x' => let pb := (snocBitsEquiv i).symm x'
      getOpt (Function.update m p (setOpt (m p) b v) pb.1) pb.2 := by
  funext x'
  by_cases hx : x' = snocBitsEquiv i (p, b)
  · subst hx
    cases b <;> simp [getOpt, setOpt]
  · have hne : (snocBitsEquiv i).symm x' ≠ (p, b) := fun h =>
      hx ((snocBitsEquiv i).symm.injective (by simpa using h))
    by_cases hp : ((snocBitsEquiv i).symm x').1 = p
    · have hb : ((snocBitsEquiv i).symm x').2 ≠ b := fun h => hne (Prod.ext hp h)
      cases b <;> cases hb2 : ((snocBitsEquiv i).symm x').2 <;> simp_all [getOpt, setOpt]
    · simp [hx, hp]

private theorem eval_ggmPairFullLoop_none_branch
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (_hi : i < d)
    (m : BitString i → Option Seed × Option Seed) (p : BitString i) (b : Bool)
    (s : BitString (d - (i + 1))) (st' : State)
    (hg : getOpt (m p) b = none)
    (k : (BitString i → Option (Seed × Seed)) → Option (State × Seed) → PMF Bool) :
    ((PMF.uniformOfFintype Seed).bind fun v =>
      (completeOpt (Function.update m p (setOpt (m p) b v))).bind fun c =>
        k c (some (st', ggmEval H a v s))) =
      (completeOpt m).bind fun c =>
        match c p with
        | some pair => k c (some (st', ggmEval H a (if b then pair.2 else pair.1) s))
        | none =>
          (PMF.uniformOfFintype Seed).bind fun w0 =>
            (PMF.uniformOfFintype Seed).bind fun w1 =>
              k (Function.update c p (some (w0, w1)))
                (some (st', ggmEval H a (if b then w1 else w0) s)) := by
  cases hother : getOpt (m p) (!b) with
  | some w =>
    have hmp : m p = if b then (some w, none) else (none, some w) := by
      cases b <;> cases h : m p <;> simp_all [getOpt]
    conv_rhs => rw [← completeOpt_bind_update_some_other m p b w hmp, PMF.bind_bind]
    refine congrArg ((PMF.uniformOfFintype Seed).bind ·) (funext fun v => ?_)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
    have hfull : Function.update m p (setOpt (m p) b v) p =
        (if b then (some w, some v) else (some v, some w)) := by
      cases b <;> simp [setOpt, hmp]
    have hcp := completeOpt_support_of_full (Function.update m p (setOpt (m p) b v)) p
      (if b then w else v) (if b then v else w)
      (by cases b <;> simpa using hfull) hc
    cases b <;> simp [hcp]
  | none =>
    have hmp : m p = (none, none) := by
      cases b <;> cases h : m p <;> simp_all [getOpt]
    simp_rw [completeOpt_update_none_eq m p b hmp, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    calc ((PMF.uniformOfFintype Seed).bind fun v =>
          (PMF.uniformOfFintype Seed).bind fun w =>
            (completeOpt m).bind fun c =>
              k (Function.update c p (some (if b then (w, v) else (v, w))))
                (some (st', ggmEval H a v s)))
        = (completeOpt m).bind fun c =>
          (PMF.uniformOfFintype Seed).bind fun v =>
            (PMF.uniformOfFintype Seed).bind fun w =>
              k (Function.update c p (some (if b then (w, v) else (v, w))))
                (some (st', ggmEval H a v s)) := by
          simp_rw [PMF.bind_comm (PMF.uniformOfFintype Seed) (completeOpt m)]
      _ = _ := by
          refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
          have hcp := completeOpt_support_of_none m p hmp hc
          simp only [hcp]
          cases b
          · rfl
          · exact PMF.bind_comm _ _ _

private theorem eval_ggmPairFullLoop_step
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i < d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (r' : ℕ) (m : BitString i → Option Seed × Option Seed) (st : Option (State × Seed))
    (ih : ∀ m' st',
      ProbComp.eval ((ggmLevelLoop a (i + 1) hi B
          (fun x' => let pb := (snocBitsEquiv i).symm x'; getOpt (m' pb.1) pb.2) r' st').run
          fun x => pure (H x)) =
        (completeOpt m').bind fun c =>
          ProbComp.eval ((ggmPairFullLoop a i hi B c r' st').run fun x => pure (H x))) :
    ProbComp.eval ((ggmLevelLoop a (i + 1) hi B
        (fun x' => let pb := (snocBitsEquiv i).symm x'; getOpt (m pb.1) pb.2) (r' + 1) st).run
        fun x => pure (H x)) =
      (completeOpt m).bind fun c =>
        ProbComp.eval ((ggmPairFullLoop a i hi B c (r' + 1) st).run fun x => pure (H x)) := by
  unfold ggmLevelLoop ggmPairFullLoop
  simp only [run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr _ => simp [PMF.bind_const]
  | inl q =>
    set p := prefixBits i hi.le q.1
    set b := midBit i hi q.1
    set s := suffixBits (i + 1) hi q.1
    have hpref : prefixBits (i + 1) hi q.1 = snocBitsEquiv i (p, b) := prefixBits_succ hi q.1
    have hsym : (snocBitsEquiv i).symm (prefixBits (i + 1) hi q.1) = (p, b) := by
      rw [hpref, Equiv.symm_apply_apply]
    dsimp only
    rw [hsym]
    cases hg : getOpt (m p) b with
    | some v =>
      simp only [run_bind, run_ggmEvalM, pure_bind, ih m]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      obtain ⟨pair, hcp, hv⟩ := completeOpt_support_of_getOpt_some m p b v hg hc
      rw [hcp, ← hv]
      simp only [run_bind, run_ggmEvalM, pure_bind]
      rfl
    | none =>
      simp only [run_bind, run_sample, run_ggmEvalM, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      simp_rw [hpref, optLookup_update_eq m p b, ih]
      refine (eval_ggmPairFullLoop_none_branch H a i hi m p b s q.2 hg
        fun c st' => ProbComp.eval ((ggmPairFullLoop a i hi B c r' st').run
          fun x => pure (H x))).trans ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
      cases hc : c p <;>
        simp [run_bind, run_sample, run_ggmEvalM, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform] <;>
        rfl

/-- `ggmStepLoop` at `j = q, mode = none` matches `ggmLevelLoop (i + 1)`. -/
public theorem eval_ggmStepLoop_full_eq_level_succ
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i < d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) (q : ℕ) :
    ProbComp.eval ((ggmStepLoop a i hi q none B 0 (fun _ => none) q none).run
        fun x => pure (H x)) =
      ProbComp.eval ((ggmLevelLoop a (i + 1) hi B (fun _ => none) q none).run
        fun x => pure (H x)) := by
  refine (eval_ggmStepLoop_full_eq_pairFull H a i hi q B q 0 (by omega)
    (fun _ => none) none).trans ?_
  have hall : ∀ (r : ℕ) (m : BitString i → Option Seed × Option Seed) (st : Option (State × Seed)),
      ProbComp.eval ((ggmLevelLoop a (i + 1) hi B
          (fun x' => let pb := (snocBitsEquiv i).symm x'; getOpt (m pb.1) pb.2) r st).run
          fun x => pure (H x)) =
        (completeOpt m).bind fun c =>
          ProbComp.eval ((ggmPairFullLoop a i hi B c r st).run fun x => pure (H x)) := by
    intro r
    induction r with
    | zero =>
      intro m st
      unfold ggmLevelLoop ggmPairFullLoop
      simp only [run_bind, ProbComp.eval_bind, PMF.bind_const]
    | succ r' ih =>
      exact fun m st => eval_ggmPairFullLoop_step H a i hi B r' m st ih
  have h := hall q (fun _ => (none, none)) none
  rw [completeOpt_all_none, PMF.pure_bind] at h
  have hnone : (fun x' : BitString (i + 1) =>
      let pb := (snocBitsEquiv i).symm x'; getOpt (Seed := Seed) (none, none) pb.2) =
      fun _ => none := funext fun x' => by
    dsimp only
    cases ((snocBitsEquiv i).symm x').2 <;> rfl
  rw [hnone] at h
  exact h.symm

/-- Pull the fresh seed `u` for the `j`-th newly queried `i`-bit prefix outside `ggmStepLoop`. -/
public theorem eval_ggmHybrid_eq_bind_u
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i < d) (j : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r k : ℕ) (_hk : k ≤ j) (c : BitString i → Option (Seed × Seed))
      (st : Option (State × Seed)),
      ProbComp.eval ((ggmStepLoop a i hi j none B k c r st).run fun x => pure (H x)) =
        (PMF.uniformOfFintype Seed).bind fun u =>
          ProbComp.eval ((ggmStepLoop a i hi j (some (H (a, false, u), H (a, true, u)))
            B k c r st).run fun x => pure (H x))
  | 0, _, _, _, _ => by
    unfold ggmStepLoop
    simp only [run_bind, ProbComp.eval_bind, PMF.bind_const]
  | r' + 1, k, hk, c, st => by
    unfold ggmStepLoop
    simp only [run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => simp [PMF.bind_const]
    | inl q =>
      dsimp only
      cases hc : c (prefixBits i hi.le q.1) with
      | some _ =>
        simp only [run_bind, run_ggmEvalM, pure_bind]
        exact eval_ggmHybrid_eq_bind_u H a i hi j B r' k hk c _
      | none =>
        by_cases hlt : k < j
        · simp only [ggmStepPair, hlt, ↓reduceIte, run_bind, run_sample, run_pure, run_ggmEvalM,
            pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind]
          conv_rhs =>
            rw [PMF.bind_comm]
            arg 2
            ext w0
            rw [PMF.bind_comm]
          congr 1
          funext w0
          congr 1
          funext w1
          exact eval_ggmHybrid_eq_bind_u H a i hi j B r' (k + 1) (by omega) _ _
        · have heq : k = j := by omega
          subst heq
          simp only [ggmStepPair, Nat.lt_irrefl, ↓reduceIte, run_bind, run_sample, run_query,
            run_pure, run_ggmEvalM, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          congr 1
          funext u
          rw [ggmStepLoop_gt_eq a i hi (j := k) (j' := k) (mode := none)
            (mode' := some (H (a, false, u), H (a, true, u))) B r' (k + 1)
            (Or.inl (Nat.lt_succ_self k)) (Nat.lt_succ_self k)]

private theorem uniform_bind_swap2 {α : Type} (F : Seed → Seed → Seed → Seed → PMF α) :
    (PMF.uniformOfFintype Seed).bind (fun v0 =>
      (PMF.uniformOfFintype Seed).bind (fun v1 =>
        (PMF.uniformOfFintype Seed).bind (fun w0 =>
          (PMF.uniformOfFintype Seed).bind (fun w1 => F w0 w1 v0 v1)))) =
    (PMF.uniformOfFintype Seed).bind (fun w0 =>
      (PMF.uniformOfFintype Seed).bind (fun w1 =>
        (PMF.uniformOfFintype Seed).bind (fun v0 =>
          (PMF.uniformOfFintype Seed).bind (fun v1 => F w0 w1 v0 v1)))) := by
  conv_lhs =>
    arg 2
    ext v0
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1
  funext w0
  conv_lhs =>
    arg 2
    ext v0
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]

/-- Pull the fresh pair `(v0, v1)` for the `j`-th newly queried `i`-bit prefix outside
`ggmStepLoop` at index `j + 1`. -/
public theorem eval_ggmHybrid_succ_eq_bind_v
    (H : Salt × Bool × Seed → Seed) (a : Salt) {d : ℕ} (i : ℕ) (hi : i < d) (j : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r k : ℕ) (_hk : k ≤ j) (c : BitString i → Option (Seed × Seed))
      (st : Option (State × Seed)),
      ProbComp.eval ((ggmStepLoop a i hi (j + 1) none B k c r st).run fun x => pure (H x)) =
        (PMF.uniformOfFintype Seed).bind fun v0 =>
          (PMF.uniformOfFintype Seed).bind fun v1 =>
            ProbComp.eval ((ggmStepLoop a i hi j (some (v0, v1)) B k c r st).run
              fun x => pure (H x))
  | 0, _, _, _, _ => by
    unfold ggmStepLoop
    simp only [run_bind, ProbComp.eval_bind, PMF.bind_const]
  | r' + 1, k, hk, c, st => by
    unfold ggmStepLoop
    simp only [run_bind, ProbComp.eval_bind]
    conv_rhs =>
      arg 2
      ext v0
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    congr 1
    funext resp
    cases resp with
    | inr _ => simp [PMF.bind_const]
    | inl q =>
      dsimp only
      cases hc : c (prefixBits i hi.le q.1) with
      | some _ =>
        simp only [run_bind, run_ggmEvalM, pure_bind]
        exact eval_ggmHybrid_succ_eq_bind_v H a i hi j B r' k hk c _
      | none =>
        by_cases hlt : k < j
        · have hlt' : k < j + 1 := by omega
          simp only [ggmStepPair, hlt, hlt', ↓reduceIte, run_bind, run_sample, run_pure,
            run_ggmEvalM, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          rw [uniform_bind_swap2]
          congr 1
          funext w0
          congr 1
          funext w1
          exact eval_ggmHybrid_succ_eq_bind_v H a i hi j B r' (k + 1) (by omega) _ _
        · have heq : k = j := by omega
          subst heq
          have hlt' : k < k + 1 := Nat.lt_succ_self k
          simp only [ggmStepPair, hlt', Nat.lt_irrefl, ↓reduceIte, run_bind, run_sample, run_pure,
            run_ggmEvalM, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          congr 1
          funext v0
          congr 1
          funext v1
          rw [ggmStepLoop_gt_eq a i hi (j := k + 1) (j' := k) (mode := none)
            (mode' := some (v0, v1)) B r' (k + 1)
            (Or.inr ⟨rfl, rfl⟩) (Nat.lt_succ_self k)]

end Hybrids

end Cslib.Crypto.AIROM.SaltedGGM
