/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Chameleon Hash: Definitions, Uniformity, and Extraction

Formalizes the discrete-log / Pedersen-style salted random-oracle chameleon hash (trapdoor hash)
over a `ZMod q`-module `G` with generator `g : G`, public key `pk = sk * g`, and salted
hash-to-scalar oracle `H : Salt x (G x M) -> ZMod q`:

* `chHash H g a pk m r = r * g + H (a, (pk, m)) * pk`,
* `chForge H g a sk m r m' = r + (H (a, (sk * g, m)) - H (a, (sk * g, m'))) * sk`,
* `chExtract e e' r r' = (r - r') * (e' - e)^(-1)`.

This complements the deterministic prime-order-group chameleon hash in
`CslibFrontier.Crypto.Primitives.ChameleonHash` by hashing `(a, (pk, m))` through a salted random
oracle in the `BF-ROM` and `AI-ROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChameleonHash.ChCollision`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.ChChallenge`: collision record and per-key challenge.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.chHashEval`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chHash`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chForge`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chForgeEquiv`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chExtract`: evaluation, trapdoor collision finder,
  randomness bijection, and algebraic discrete-log extractor.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.chRoCollExp`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chRoCollGame`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chCollExp`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chCollGame`: salted RO-collision and full
  chameleon-hash collision experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.chDLGame`: trapdoor-free discrete-log extraction game
  wrapper for `BF-ROM` adversaries.

## Main results

* `Cslib.Crypto.AIROM.SaltedChameleonHash.chHash_chForge`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chForge_self`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chForge_comp`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chForge_unique`: exact trapdoor collision correctness,
  groupoid laws, and uniqueness.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.uniform_map_chForge`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.eval_chForge_pair_eq`: exact trapdoor randomness
  uniformity and opening indistinguishability (statistical distance `0`).
* `Cslib.Crypto.AIROM.SaltedChameleonHash.chExtract_eq_of_nontrivial_coll`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.chExtract_eq_of_coll`: exact discrete-log extraction
  from any collision with distinct hash scalars.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.isQueryBounded_chRoCollExp`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.isQueryBounded_chCollExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedChameleonHash

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Scheme Records, Hash Evaluation, and Trapdoor Forging -/

/-- Candidate collision `(m, m', r, r')` for the salted random-oracle chameleon hash. -/
public structure ChCollision (M : Type) (q : ℕ) where
  /-- First message. -/
  m : M
  /-- Second message. -/
  m' : M
  /-- Opening randomness for `m`. -/
  r : ZMod q
  /-- Opening randomness for `m'`. -/
  r' : ZMod q
  deriving DecidableEq

/-- Challenge delivered to a salted chameleon-hash collision adversary: public key `pk` and
public per-key salt `salt`. -/
public structure ChChallenge (G Salt : Type) where
  /-- Public key `sk * g`. -/
  pk : G
  /-- Public per-key salt bound into the random-oracle input. -/
  salt : Salt
  deriving DecidableEq

/-- Abbreviation for a `BF-ROM` salted chameleon-hash collision adversary. -/
public abbrev ChOnline (G Salt M : Type) (q : ℕ) :=
  ChChallenge G Salt → ProbOracleComp (fun _ : Salt × (G × M) => ZMod q) (ChCollision M q)

/-- Abbreviation for an `(S, T)`-`AI-ROM` salted chameleon-hash collision adversary. -/
public abbrev ChAdversary (G Salt M : Type) (q S : ℕ) :=
  AIROMAdversary (Salt × (G × M)) (ZMod q) S (ChChallenge G Salt) (ChCollision M q)

section Algebra

variable {G Salt M : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Core Pedersen-style evaluation given a precomputed hash scalar `e : ZMod q`:
`r * g + e * pk`. -/
@[expose] public def chHashEval (g pk : G) (r e : ZMod q) : G :=
  r • g + e • pk

/-- Salted random-oracle chameleon hash: `r * g + H (a, (pk, m)) * pk`. -/
@[expose] public def chHash (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt) (pk : G) (m : M)
    (r : ZMod q) : G :=
  chHashEval g pk r (H (a, (pk, m)))

/-- Trapdoor collision finder: given secret key `sk` (with `pk = sk * g`), opening `(m, r)`, and
target message `m'`, outputs `r + (H (a, (sk * g, m)) - H (a, (sk * g, m'))) * sk`. -/
@[expose] public def chForge (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt) (sk : ZMod q) (m : M)
    (r : ZMod q) (m' : M) : ZMod q :=
  r + (H (a, (sk • g, m)) - H (a, (sk • g, m'))) * sk

/-- Algebraic discrete-log extractor from two openings `(r, e)` and `(r', e')`:
`(r - r') * (e' - e)^(-1)`. -/
@[expose] public def chExtract (e e' r r' : ZMod q) : ZMod q :=
  (r - r') * (e' - e)⁻¹

/-- Equivalent single-scalar-multiplication form under `pk = sk * g`. -/
public theorem chHashEval_smul_eq (g : G) (sk r e : ZMod q) :
    chHashEval g (sk • g) r e = (r + e * sk) • g := by
  simp only [chHashEval, smul_smul, ← add_smul]

/-- Exact trapdoor collision correctness: `chForge` preserves the salted chameleon hash value. -/
@[simp] public theorem chHash_chForge (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m : M) (r : ZMod q) (m' : M) :
    chHash H g a (sk • g) m' (chForge H g a sk m r m') = chHash H g a (sk • g) m r := by
  simp only [chHash, chHashEval, chForge, add_smul, mul_smul, sub_smul]
  abel

/-- Forging from `m` to itself leaves the randomness unchanged. -/
@[simp] public theorem chForge_self (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m : M) (r : ZMod q) :
    chForge H g a sk m r m = r := by
  simp [chForge]

/-- Sequential trapdoor rewrites compose cleanly (groupoid law). -/
@[simp] public theorem chForge_comp (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m m' m'' : M) (r : ZMod q) :
    chForge H g a sk m' (chForge H g a sk m r m') m'' = chForge H g a sk m r m'' := by
  simp only [chForge]
  ring

/-- When `k |-> k * g` is injective, `chForge` returns the unique randomness colliding `m'` with
`(m, r)` under public key `sk * g`. -/
public theorem chForge_unique (H : Salt × (G × M) → ZMod q) {g : G}
    (hg : Function.Injective fun k : ZMod q => k • g) (a : Salt) (sk : ZMod q) (m m' : M)
    (r r' : ZMod q)
    (hcoll : chHash H g a (sk • g) m' r' = chHash H g a (sk • g) m r) :
    r' = chForge H g a sk m r m' := by
  simp only [chHash, chHashEval_smul_eq] at hcoll
  have hlin : r' + H (a, (sk • g, m')) * sk = r + H (a, (sk • g, m)) * sk := hg hcoll
  simp only [chForge]
  linear_combination hlin

/-- For fixed `(H, g, a, sk, m, m')`, `chForge` is a bijection `ZMod q ~= ZMod q`. -/
@[expose] public def chForgeEquiv (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m m' : M) : ZMod q ≃ ZMod q :=
  Equiv.addRight ((H (a, (sk • g, m)) - H (a, (sk • g, m'))) * sk)

/-- Evaluation formula for `chForgeEquiv`. -/
@[simp] public theorem chForgeEquiv_apply (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m m' : M) (r : ZMod q) :
    chForgeEquiv H g a sk m m' r = chForge H g a sk m r m' :=
  rfl

/-- Inverse of `chForgeEquiv` simply swaps `(m, m')`. -/
@[simp] public theorem chForgeEquiv_symm_apply (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m m' : M) (r' : ZMod q) :
    (chForgeEquiv H g a sk m m').symm r' = chForge H g a sk m' r' m := by
  simp only [chForgeEquiv, Equiv.addRight_symm, Equiv.coe_addRight, chForge]
  ring

/-- **Exact Trapdoor Randomness Uniformity.** For any secret key `sk` and messages `(m, m')`,
`chForge` maps uniform randomness `r` to uniform randomness `r'`. -/
public theorem uniform_map_chForge [NeZero q] (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m m' : M) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => chForge H g a sk m r m') =
      PMF.uniformOfFintype (ZMod q) :=
  PMF.uniformOfFintype_map_equiv (chForgeEquiv H g a sk m m')

/-- **Exact Trapdoor Opening Indistinguishability.** For uniform `r : ZMod q`, the forged hash-and-
randomness pair `(chHash H g a (sk * g) m r, chForge H g a sk m r m')` has the exact same `PMF`
as a fresh pair `(chHash H g a (sk * g) m' r', r')` (statistical distance `0`). -/
public theorem eval_chForge_pair_eq [NeZero q] (H : Salt × (G × M) → ZMod q) (g : G) (a : Salt)
    (sk : ZMod q) (m m' : M) :
    (PMF.uniformOfFintype (ZMod q)).map
        (fun r => (chHash H g a (sk • g) m r, chForge H g a sk m r m')) =
      (PMF.uniformOfFintype (ZMod q)).map
        (fun r' => (chHash H g a (sk • g) m' r', r')) := by
  have hcomp : (fun r => (chHash H g a (sk • g) m r, chForge H g a sk m r m')) =
      (fun r' => (chHash H g a (sk • g) m' r', r')) ∘ chForgeEquiv H g a sk m m' := by
    funext r
    exact Prod.ext (chHash_chForge H g a sk m r m').symm rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]

/-- **Algebraic Discrete-Log Extraction (evaluation form).** Over a prime order `q` with injective
base map `k |-> k * g`, any collision with distinct hash scalars `e != e'` directly recovers
`sk`. -/
public theorem chExtract_eq_of_nontrivial_coll [Fact q.Prime] {g : G}
    (hg : Function.Injective fun k : ZMod q => k • g)
    {sk r r' e e' : ZMod q}
    (hcoll : chHashEval g (sk • g) r e = chHashEval g (sk • g) r' e')
    (hne : e ≠ e') :
    chExtract e e' r r' = sk := by
  rw [chHashEval_smul_eq, chHashEval_smul_eq] at hcoll
  have hlin : r + e * sk = r' + e' * sk := hg hcoll
  have hdiff : (e' - e) * sk = r - r' := by linear_combination -hlin
  have hene : e' - e ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [chExtract, ← hdiff, mul_right_comm, mul_inv_cancel₀ hene, one_mul]

/-- **Algebraic Discrete-Log Extraction (hash form).** Any chameleon-hash collision `(m, r)` vs
`(m', r')` under `pk = sk * g` with `H (a, (pk, m)) != H (a, (pk, m'))` directly recovers `sk`. -/
public theorem chExtract_eq_of_coll [Fact q.Prime] (H : Salt × (G × M) → ZMod q) {g : G}
    (hg : Function.Injective fun k : ZMod q => k • g) (a : Salt) {sk : ZMod q}
    {m m' : M} {r r' : ZMod q}
    (hcoll : chHash H g a (sk • g) m r = chHash H g a (sk • g) m' r')
    (hne : H (a, (sk • g, m)) ≠ H (a, (sk • g, m'))) :
    chExtract (H (a, (sk • g, m))) (H (a, (sk • g, m'))) r r' = sk :=
  chExtract_eq_of_nontrivial_coll hg hcoll hne

end Algebra

/-! ### Collision Experiments, `AI-ROM` Games, and Trapdoor-Free DL Game -/

section Experiments

variable {G Salt M : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  [Fact q.Prime]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [DecidableEq G] [DecidableEq M]

/-- Salted random-oracle collision experiment induced by a chameleon-hash adversary: samples
uniform `sk <- (ZMod q)^*` and salt `a <- Salt`, runs `B (pk, a)`, queries `H (a, (pk, m))` and
`H (a, (pk, m'))`, and accepts iff `m != m'` and both hash scalars agree. -/
@[expose] public noncomputable def chRoCollExp (g : G) (B : ChOnline G Salt M q) :
    ProbOracleComp (fun _ : Salt × (G × M) => ZMod q) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ (ZMod q)ˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk : G := (sk : ZMod q) • g
  let c ← B ⟨pk, a⟩
  let e ← ProbOracleComp.query (a, (pk, c.m))
  let e' ← ProbOracleComp.query (a, (pk, c.m'))
  return decide (c.m ≠ c.m' ∧ e = e')

/-- Full salted chameleon-hash collision-resistance experiment: samples uniform `sk <- (ZMod q)^*`
and salt `a <- Salt`, runs `B (pk, a)`, queries `H (a, (pk, m))` and `H (a, (pk, m'))`, and
accepts iff `m != m'` and `chHashEval g pk c.r e = chHashEval g pk c.r' e'`. -/
@[expose] public noncomputable def chCollExp (g : G) (B : ChOnline G Salt M q) :
    ProbOracleComp (fun _ : Salt × (G × M) => ZMod q) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ (ZMod q)ˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk : G := (sk : ZMod q) • g
  let c ← B ⟨pk, a⟩
  let e ← ProbOracleComp.query (a, (pk, c.m))
  let e' ← ProbOracleComp.query (a, (pk, c.m'))
  return decide (c.m ≠ c.m' ∧ chHashEval g pk c.r e = chHashEval g pk c.r' e')

/-- The `AI-ROM` salted random-oracle collision game for `chRoCollExp`. -/
@[expose] public noncomputable def chRoCollGame [Fintype G] [Fintype M] {S : ℕ}
    (g : G) (A : ChAdversary G Salt M q S) : Game :=
  airomGame (chRoCollExp g) A

/-- The `AI-ROM` full salted chameleon-hash collision-resistance game for `chCollExp`. -/
@[expose] public noncomputable def chCollGame [Fintype G] [Fintype M] {S : ℕ}
    (g : G) (A : ChAdversary G Salt M q S) : Game :=
  airomGame (chCollExp g) A

/-- Trapdoor-free discrete-log extraction game wrapper in the `BF-ROM`: samples uniform
`sk <- (ZMod q)^*`, salt `a <- Salt`, and `H <- O.toPMF`, runs `B (sk * g, a)` using only
`pk` (never `sk`), queries `e = H (a, (pk, c.m))` and `e' = H (a, (pk, c.m'))`, and accepts iff
`chExtract e e' c.r c.r' = (sk : ZMod q)`. -/
@[expose] public noncomputable def chDLGame [Fintype G] [Fintype M] {P : ℕ}
    (g : G) (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (B : ChOnline G Salt M q) : Game :=
  bfromGame O (fun B' => do
    let sk ← ProbOracleComp.sample ($ᵗ (ZMod q)ˣ)
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let pk : G := (sk : ZMod q) • g
    let c ← B' ⟨pk, a⟩
    let e ← ProbOracleComp.query (a, (pk, c.m))
    let e' ← ProbOracleComp.query (a, (pk, c.m'))
    return decide (chExtract e e' c.r c.r' = (sk : ZMod q))) B

omit [DecidableEq Salt] [DecidableEq G] in
/-- `chRoCollExp` turns a `T`-query adversary into a `(T + 2)`-query experiment. -/
public theorem isQueryBounded_chRoCollExp {T : ℕ} (g : G) {B : ChOnline G Salt M q}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (chRoCollExp g B).IsQueryBounded (T + 2) := by
  unfold chRoCollExp
  refine ((IsQueryBounded.sample ($ᵗ (ZMod q)ˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (hB ⟨(sk : ZMod q) • g, a⟩).bind fun c =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

omit [DecidableEq Salt] in
/-- `chCollExp` turns a `T`-query adversary into a `(T + 2)`-query experiment. -/
public theorem isQueryBounded_chCollExp {T : ℕ} (g : G) {B : ChOnline G Salt M q}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (chCollExp g B).IsQueryBounded (T + 2) := by
  unfold chCollExp
  refine ((IsQueryBounded.sample ($ᵗ (ZMod q)ˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (hB ⟨(sk : ZMod q) • g, a⟩).bind fun c =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- Sanity check on `chDLGame`: a constant adversary outputting equal randomness `r = r' = 0`
always extracts `0 != (sk : ZMod q)` and therefore wins with exact probability `0`. -/
@[simp] public theorem succProbability_chDLGame_const_zero [Fintype G] [Fintype M] {P : ℕ}
    (g : G) (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P) (m0 m1 : M) :
    Game.succProbability (chDLGame g O fun _ => pure ⟨m0, m1, 0, 0⟩) = 0 := by
  have hfalse : chDLGame g O (fun _ => pure ⟨m0, m1, 0, 0⟩) = PMF.pure false := by
    unfold chDLGame bfromGame evalAgainstOracle
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
        fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    simp [chExtract, (Units.ne_zero sk).symm]
  rw [hfalse]
  simp [Game.succProbability]

end Experiments

end Cslib.Crypto.AIROM.SaltedChameleonHash
