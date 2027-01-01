/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Binary-Tree GGM Puncturable PRF: Definitions and Query Bounds

This module defines a depth-`d` binary-tree Goldreich-Goldwasser-Micali (GGM) puncturable PRF
instantiated from a salted random oracle `H : Salt x K x Bool -> K`, where the length-doubling
generator under public salt `a : Salt` sends a node key `k : K` to
`(H (a, k, false), H (a, k, true))`.

## Main definitions

* `Cslib.Crypto.AIROM.PuncturedPPRFKey`: punctured key storing `point : Fin d -> Bool` and its
  sibling co-path `copath : Fin d -> K`.
* `Cslib.Crypto.AIROM.evalPPRF`: full GGM tree evaluation from a root key along `x : Fin d -> Bool`.
* `Cslib.Crypto.AIROM.puncturePPRF`: sibling co-path of `d` intermediate nodes along
  `xstar : Fin d -> Bool`.
* `Cslib.Crypto.AIROM.evalPunctured`: punctured evaluation returning `none` at `xstar` and
  `some (evalPPRF H a k x)` on every `x != xstar`.
* `Cslib.Crypto.AIROM.punctureAndEvalM`: oracle-query computation producing both the co-path and
  target output in `2 * d` oracle queries.
* `Cslib.Crypto.AIROM.saltedPprfRealExp`, `Cslib.Crypto.AIROM.saltedPprfIdealExp`: selective
  punctured pseudorandomness experiments given salt `a` and punctured key `pk`.
* `Cslib.Crypto.AIROM.saltedPprfRealGame`, `Cslib.Crypto.AIROM.saltedPprfIdealGame`: their
  `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.evalPunctured_eq_of_ne`: exact agreement between `evalPunctured` and
  `evalPPRF` on every `x != xstar`.
* `Cslib.Crypto.AIROM.evalPunctured_self`: evaluating a punctured key at its punctured point
  returns `none`.
* `Cslib.Crypto.AIROM.run_punctureAndEvalM`: running `punctureAndEvalM` against a fixed oracle `H`
  produces `(puncturePPRF H a k xstar, evalPPRF H a k xstar)`.
* `Cslib.Crypto.AIROM.isQueryBounded_punctureAndEvalM`: `punctureAndEvalM` makes at most `2 * d`
  oracle queries.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedPprfRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPprfIdealExp`: both experiments lift a `T`-query
  distinguisher to a `(T + 2 * d)`-query Boolean oracle program.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Salted Binary-Tree GGM Puncturable PRF -/

/-- A punctured key for the depth-`d` salted binary-tree GGM PRF, storing the punctured input
`point` and the sibling co-path node at each tree level. -/
public structure PuncturedPPRFKey (K : Type) (d : ℕ) where
  /-- The punctured input point `x*`. -/
  point : Fin d → Bool
  /-- The sibling co-path node revealed at each level `i : Fin d`. -/
  copath : Fin d → K
  deriving DecidableEq

/-- Evaluate the depth-`d` salted binary-tree GGM PRF on input `x : Fin d -> Bool` starting from
root key `k : K` under salt `a : Salt` and oracle `H : Salt x K x Bool -> K`. -/
@[expose] public def evalPPRF {Salt K : Type} :
    ∀ {d : ℕ}, (Salt × K × Bool → K) → Salt → K → (Fin d → Bool) → K
  | 0, _, _, k, _ => k
  | _ + 1, H, a, k, x => evalPPRF H a (H (a, k, x 0)) (Fin.tail x)

/-- Compute the sibling co-path of `d` intermediate nodes along the path to `xstar`. -/
@[expose] public def puncturePPRF {Salt K : Type} :
    ∀ {d : ℕ}, (Salt × K × Bool → K) → Salt → K → (Fin d → Bool) → (Fin d → K)
  | 0, _, _, _, _ => Fin.elim0
  | _ + 1, H, a, k, xstar =>
      Fin.cons (H (a, k, !xstar 0)) (puncturePPRF H a (H (a, k, xstar 0)) (Fin.tail xstar))

/-- Tail-recursive lookup of the sibling co-path node `rem` steps below depth `i` along `xstar`,
making `rem + 1` oracle calls without allocating a `Vector` table. -/
private def puncturePPRFAtLoop {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (xstar : Fin d → Bool) :
    (rem i : ℕ) → i + rem < d → K → K
  | 0, i, hi, cur => H (a, cur, !xstar ⟨i, by omega⟩)
  | rem + 1, i, hi, cur =>
      puncturePPRFAtLoop H a xstar rem (i + 1) (by omega) (H (a, cur, xstar ⟨i, by omega⟩))

private theorem puncturePPRFAtLoop_eq {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (xstar : Fin d → Bool) :
    ∀ (m i : ℕ) (hi : i + m = d) (rem : ℕ) (hrem : rem < m) (cur : K),
      puncturePPRFAtLoop H a xstar rem i (by omega) cur =
        puncturePPRF H a cur (fun r : Fin m => xstar ⟨i + r.val, by omega⟩) ⟨rem, hrem⟩
  | 0, _, _, _, hrem, _ => absurd hrem (Nat.not_lt_zero _)
  | m + 1, i, hi, 0, _, cur => by
      simp only [puncturePPRFAtLoop, puncturePPRF,
        show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, Fin.cons_zero, Fin.val_zero, Nat.add_zero]
  | m + 1, i, hi, rem + 1, hrem, cur => by
      simp only [puncturePPRFAtLoop]
      rw [puncturePPRFAtLoop_eq H a xstar m (i + 1) (by omega) rem (by omega)]
      simp only [puncturePPRF,
        show (⟨rem + 1, hrem⟩ : Fin (m + 1)) = (⟨rem, by omega⟩ : Fin m).succ from rfl,
        Fin.cons_succ, Fin.val_zero, Nat.add_zero]
      congr 2
      funext r
      exact congrArg xstar (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- Per-coordinate compiler implementation of `puncturePPRF`, walking only `j.val` steps along
`xstar` (`j.val + 1` calls to `H`) without allocating a `Vector` table. Call `punctureKey` when
reading multiple co-path coordinates so the full co-path is materialized once. -/
public def puncturePPRFImpl {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (k : K) (xstar : Fin d → Bool) (j : Fin d) : K :=
  puncturePPRFAtLoop H a xstar j.val 0 (by omega) k

/-- Compiled code replaces `puncturePPRF` with `puncturePPRFImpl`, avoiding exponential closure
nesting across recursion levels and `Fin.cons` co-path lookups via a tail-recursive `j.val`-step
walk without allocating a `Vector` table. -/
@[csimp] public theorem puncturePPRF_eq_puncturePPRFImpl :
    @puncturePPRF = @puncturePPRFImpl := by
  funext Salt K d H a k xstar j
  dsimp only [puncturePPRFImpl]
  rw [puncturePPRFAtLoop_eq H a xstar d 0 (Nat.zero_add d) j.val j.isLt k]
  rw [show (fun r : Fin d => xstar ⟨0 + r.val, by omega⟩) = xstar from
        funext fun r => congrArg xstar (Fin.ext (Nat.zero_add r.val))]

/-- Construct the full punctured key `(xstar, puncturePPRF H a k xstar)`. -/
@[expose] public def punctureKey {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (k : K) (xstar : Fin d → Bool) :
    PuncturedPPRFKey K d :=
  ⟨xstar, puncturePPRF H a k xstar⟩

/-- Tail-recursive co-path builder materializing each level's sibling node into a `Vector`. -/
private def puncturePPRFLoop {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (xstar : Vector Bool d) :
    (m i : ℕ) → i + m = d → K → Vector K i → Vector K d
  | 0, _, hi, _, acc => acc.cast hi
  | m + 1, i, hi, cur, acc =>
      let b := xstar[i]'(by omega)
      let sib := H (a, cur, !b)
      let next := H (a, cur, b)
      puncturePPRFLoop H a xstar m (i + 1) (by omega) next (acc.push sib)

private theorem puncturePPRFLoop_get {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (xstar : Vector Bool d) :
    ∀ (m i : ℕ) (hi : i + m = d) (cur : K) (acc : Vector K i) (j : Fin d),
      (puncturePPRFLoop H a xstar m i hi cur acc)[j.val] =
        if hj : j.val < i then
          acc[j.val]
        else
          puncturePPRF H a cur (fun r : Fin m => xstar[i + r.val]'(by omega))
            ⟨j.val - i, by omega⟩
  | 0, i, hi, _, acc, j => by
      have hj : j.val < i := by omega
      simp only [puncturePPRFLoop, hj, ↓reduceDIte, Vector.getElem_cast]
  | m + 1, i, hi, cur, acc, j => by
      dsimp only [puncturePPRFLoop]
      rw [puncturePPRFLoop_get H a xstar m (i + 1) (by omega)]
      by_cases hlt : j.val < i
      · have hlt' : j.val < i + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte, Vector.getElem_push_lt hlt]
      · by_cases heq : j.val = i
        · subst heq
          simp only [hlt, Nat.lt_succ_self, ↓reduceDIte, Vector.getElem_push_eq,
            show (⟨j.val - j.val, by omega⟩ : Fin (m + 1)) = 0 from Fin.ext (Nat.sub_self _),
            puncturePPRF, Fin.cons_zero, Fin.val_zero, Nat.add_zero]
        · have hge' : ¬ j.val < i + 1 := by omega
          simp only [hlt, hge', ↓reduceDIte,
            show (⟨j.val - i, by omega⟩ : Fin (m + 1)) =
                (⟨j.val - (i + 1), by omega⟩ : Fin m).succ from
              Fin.ext (by dsimp [Fin.succ]; omega),
            puncturePPRF, Fin.cons_succ, Fin.val_zero, Nat.add_zero]
          congr 2
          funext r
          congr 1
          simp only [Fin.val_succ]
          omega

/-- Materialized compiler implementation of `punctureKey`, computing `xstar` and each level's node
key and co-path sibling once into `Vector` tables while returning the `PuncturedPPRFKey` structure
so LCNF cannot eta-expand across the `let` bindings. -/
public def punctureKeyImpl {Salt K : Type} {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (k : K) (xstar : Fin d → Bool) :
    PuncturedPPRFKey K d :=
  let xstarVec := Vector.ofFn xstar
  let copathVec := puncturePPRFLoop H a xstarVec d 0 (Nat.zero_add d) k
    ⟨Array.emptyWithCapacity d, rfl⟩
  ⟨fun i => xstarVec[i.val], fun j => copathVec[j.val]⟩

/-- Compiled code replaces `punctureKey` with `punctureKeyImpl`, materializing `point` and
`copath` once in `2 * d` oracle calls and returning the `PuncturedPPRFKey` structure directly. -/
@[csimp] public theorem punctureKey_eq_punctureKeyImpl :
    @punctureKey = @punctureKeyImpl := by
  funext Salt K d H a k xstar
  dsimp only [punctureKey, punctureKeyImpl]
  congr 1
  · exact funext fun i => (Vector.getElem_ofFn i.isLt).symm
  · funext j
    rw [puncturePPRFLoop_get]
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    rw [show (fun r : Fin d => (Vector.ofFn xstar)[0 + r.val]'(by omega)) = xstar from
          funext fun r => by simp only [Nat.zero_add, Vector.getElem_ofFn]]

/-- Evaluate a punctured GGM key `pk` on input `x`, returning `none` when `x = pk.point`. -/
@[expose] public def evalPunctured {Salt K : Type} :
    ∀ {d : ℕ}, (Salt × K × Bool → K) → Salt → PuncturedPPRFKey K d → (Fin d → Bool) → Option K
  | 0, _, _, _, _ => none
  | _ + 1, H, a, pk, x =>
      if x 0 = pk.point 0 then
        evalPunctured H a ⟨Fin.tail pk.point, Fin.tail pk.copath⟩ (Fin.tail x)
      else
        some (evalPPRF H a (pk.copath 0) (Fin.tail x))

/-- **Puncturing Correctness.** Evaluating a punctured key at any `x != xstar` yields
`some (evalPPRF H a k x)`. -/
public theorem evalPunctured_eq_of_ne {Salt K : Type} :
    ∀ {d : ℕ} (H : Salt × K × Bool → K) (a : Salt) (k : K) {xstar x : Fin d → Bool},
      x ≠ xstar →
      evalPunctured H a (punctureKey H a k xstar) x = some (evalPPRF H a k x)
  | 0, _, _, _, xstar, x, hne => absurd (Subsingleton.elim x xstar) hne
  | _ + 1, H, a, k, xstar, x, hne => by
    rw [evalPunctured, punctureKey, puncturePPRF, evalPPRF]
    by_cases h0 : x 0 = xstar 0
    · have htne : Fin.tail x ≠ Fin.tail xstar := by
        intro ht
        apply hne
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail xstar, h0, ht]
      simp only [h0, ↓reduceIte, Fin.tail_cons]
      exact evalPunctured_eq_of_ne H a (H (a, k, xstar 0)) htne
    · have hb : x 0 = !xstar 0 := by
        cases hx : x 0 <;> cases hs : xstar 0 <;> simp_all
      simp only [h0, ↓reduceIte, Fin.cons_zero]
      rw [hb]

/-- Evaluating any punctured key at its punctured point returns `none`. -/
@[simp] public theorem evalPunctured_self {Salt K : Type} :
    ∀ {d : ℕ} (H : Salt × K × Bool → K) (a : Salt) (pk : PuncturedPPRFKey K d),
      evalPunctured H a pk pk.point = none
  | 0, _, _, _ => rfl
  | _ + 1, H, a, pk => by
    simp only [evalPunctured, ↓reduceIte]
    exact evalPunctured_self H a ⟨Fin.tail pk.point, Fin.tail pk.copath⟩

/-! ### Oracle-Query Experiments and `AI-ROM` Games -/

/-- Oracle computation producing both the sibling co-path and the target evaluation along `xstar`
using `2 * d` oracle queries. -/
@[expose] public noncomputable def punctureAndEvalM {Salt K : Type} :
    ∀ {d : ℕ}, Salt → K → (Fin d → Bool) →
      ProbOracleComp (fun _ : Salt × K × Bool => K) ((Fin d → K) × K)
  | 0, _, k, _ => pure (Fin.elim0, k)
  | _ + 1, a, k, xstar => do
    let sib ← ProbOracleComp.query (a, k, !xstar 0)
    let next ← ProbOracleComp.query (a, k, xstar 0)
    let (rest, y) ← punctureAndEvalM a next (Fin.tail xstar)
    pure (Fin.cons sib rest, y)

/-- Running `punctureAndEvalM` against a fixed oracle `H` returns
`(puncturePPRF H a k xstar, evalPPRF H a k xstar)`. -/
@[simp] public theorem run_punctureAndEvalM {Salt K : Type} (H : Salt × K × Bool → K) :
    ∀ {d : ℕ} (a : Salt) (k : K) (xstar : Fin d → Bool),
      (punctureAndEvalM a k xstar).run (fun q => pure (H q)) =
        pure (puncturePPRF H a k xstar, evalPPRF H a k xstar)
  | 0, _, _, _ => rfl
  | _ + 1, a, k, xstar => by
    simp only [punctureAndEvalM, run_bind, run_query, pure_bind,
      run_punctureAndEvalM H a (H (a, k, xstar 0)) (Fin.tail xstar), run_pure,
      puncturePPRF, evalPPRF]

/-- `punctureAndEvalM` makes at most `2 * d` oracle queries. -/
public theorem isQueryBounded_punctureAndEvalM {Salt K : Type} :
    ∀ {d : ℕ} (a : Salt) (k : K) (xstar : Fin d → Bool),
      (punctureAndEvalM a k xstar).IsQueryBounded (2 * d)
  | 0, _, _, _ => .pure _ 0
  | d' + 1, a, k, xstar => by
    unfold punctureAndEvalM
    have heq : 1 + (1 + (2 * d' + 0)) = 2 * (d' + 1) := by omega
    rw [← heq]
    exact (IsQueryBounded.query (a, k, !xstar 0)).bind fun sib =>
      (IsQueryBounded.query (a, k, xstar 0)).bind fun next =>
        (isQueryBounded_punctureAndEvalM a next (Fin.tail xstar)).bind fun p => by
          rcases p with ⟨rest, y⟩
          exact .pure ((Fin.cons sib rest : Fin (d' + 1) → K), y) 0

/-- Real selective punctured pseudorandomness experiment: sample public salt `a` and root key
`k`, compute `(copath, y) = (puncturePPRF H a k xstar, evalPPRF H a k xstar)`, and pass
`(a, <xstar, copath>, y)` to `B`. -/
@[expose] public noncomputable def saltedPprfRealExp {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {d : ℕ}
    (xstar : Fin d → Bool)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    ProbOracleComp (fun _ : Salt × K × Bool => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  let (copath, y) ← punctureAndEvalM a k xstar
  B (a, ⟨xstar, copath⟩, y)

/-- Ideal selective punctured pseudorandomness experiment: sample public salt `a`, root key `k`,
and an independent uniform challenge `y : K`, compute `copath = puncturePPRF H a k xstar`, and
pass `(a, <xstar, copath>, y)` to `B`. -/
@[expose] public noncomputable def saltedPprfIdealExp {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {d : ℕ}
    (xstar : Fin d → Bool)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    ProbOracleComp (fun _ : Salt × K × Bool => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  let (copath, _) ← punctureAndEvalM a k xstar
  let y ← ProbOracleComp.sample ($ᵗ K)
  B (a, ⟨xstar, copath⟩, y)

/-- Real `AI-ROM` game for selective punctured pseudorandomness of the salted GGM PPRF. -/
@[expose] public noncomputable def saltedPprfRealGame {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {d S : ℕ}
    (xstar : Fin d → Bool)
    (A : AIROMAdversary (Salt × K × Bool) K S (Salt × PuncturedPPRFKey K d × K) Bool) : Game :=
  airomGame (saltedPprfRealExp xstar) A

/-- Ideal `AI-ROM` game for selective punctured pseudorandomness of the salted GGM PPRF. -/
@[expose] public noncomputable def saltedPprfIdealGame {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {d S : ℕ}
    (xstar : Fin d → Bool)
    (A : AIROMAdversary (Salt × K × Bool) K S (Salt × PuncturedPPRFKey K d × K) Bool) : Game :=
  airomGame (saltedPprfIdealExp xstar) A

/-- `saltedPprfRealExp` lifts a `T`-query distinguisher to a `(T + 2 * d)`-query program. -/
public theorem isQueryBounded_saltedPprfRealExp {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {d T : ℕ}
    (xstar : Fin d → Bool)
    {B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPprfRealExp xstar B).IsQueryBounded (T + 2 * d) := by
  unfold saltedPprfRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      (isQueryBounded_punctureAndEvalM a k xstar).bind fun p =>
        hB (a, ⟨xstar, p.1⟩, p.2)).mono (by omega)

/-- `saltedPprfIdealExp` lifts a `T`-query distinguisher to a `(T + 2 * d)`-query program. -/
public theorem isQueryBounded_saltedPprfIdealExp {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {d T : ℕ}
    (xstar : Fin d → Bool)
    {B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPprfIdealExp xstar B).IsQueryBounded (T + 2 * d) := by
  unfold saltedPprfIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      (isQueryBounded_punctureAndEvalM a k xstar).bind fun p =>
        (IsQueryBounded.sample ($ᵗ K)).bind fun y =>
          hB (a, ⟨xstar, p.1⟩, y)).mono (by omega)

end Cslib.Crypto.AIROM
