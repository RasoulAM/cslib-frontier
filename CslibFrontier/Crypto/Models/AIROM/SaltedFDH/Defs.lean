/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState

/-!
# Salted Full-Domain Hash (`FDH`) Definitions in `BF-ROM` and `AI-ROM`

Core types, signing and verification algorithms, adaptive EUF-CMA and key-only EUF-KOA experiments,
query-count bounds, and the trapdoor-free Bellare-Rogaway target-inversion game for salted
Full-Domain Hash over an abstract keyed trapdoor permutation family `f : PK -> Equiv X X`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFDH.SaltedFdhSig`,
  `Cslib.Crypto.AIROM.SaltedFDH.SaltedFdhChallenge`,
  `Cslib.Crypto.AIROM.SaltedFDH.SaltedFdhQuery`: domain records for salted FDH signatures,
  per-round adversary inputs, and signing/forgery responses.
* `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhSign`,
  `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhVerify`: salted FDH signing `(a, (f pk).symm (H (a, m)))`
  and verification `sig.salt = a /\ fwd pk sig.preimage = H (a, m)`.
* `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhLoop`, `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhExp`,
  `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhGame`: adaptive `q`-signing-query EUF-CMA experiment and
  its `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhKoaExp`, `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhKoaGame`:
  key-only attack (`EUF-KOA`, zero signing queries) experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedFDH.SaltedFdhSimState`,
  `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhPlantOracle`,
  `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhSimLoop`,
  `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhTargetInvertGame`,
  `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhKoaTargetInvertGame`: trapdoor-free Bellare-Rogaway
  target-inversion simulation games using only the forward evaluation `fwd : PK -> X -> X`.

## Main results

* `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhVerify_sign`: exact signing-verification correctness.
* `Cslib.Crypto.AIROM.SaltedFDH.isQueryBounded_saltedFdhExp`,
  `Cslib.Crypto.AIROM.SaltedFDH.isQueryBounded_saltedFdhKoaExp`: experiment query bounds.
* `Cslib.Crypto.AIROM.SaltedFDH.saltedFdhTargetInvertGame_zero_queries`,
  `Cslib.Crypto.AIROM.SaltedFDH.succProbability_saltedFdhTargetInvertGame_const`: sanity and
  trapdoor-free non-vacuity checks for the target-inversion game.
-/

namespace Cslib.Crypto.AIROM.SaltedFDH

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Scheme Records and Correctness -/

/-- A salted Full-Domain Hash signature carrying the public salt `salt` and trapdoor preimage
`preimage`. -/
public structure SaltedFdhSig (Salt X : Type) where
  /-- Public salt bound to the signature. -/
  salt : Salt
  /-- Trapdoor permutation preimage `(f pk).symm (H (salt, m))`. -/
  preimage : X
  deriving DecidableEq

/-- Per-round input delivered to an adaptive EUF-CMA salted FDH adversary: public key `pk`,
public salt `salt`, and optional previous `(state, signature)` reply. -/
public structure SaltedFdhChallenge (PK Salt X State : Type) where
  /-- Public key of the trapdoor permutation family. -/
  pk : PK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Private adversary state and signature returned from the previous signing query, if any. -/
  reply : Option (State × SaltedFdhSig Salt X)

/-- Adaptive EUF-CMA adversary action: either request a signature on `msg` carrying `nextState`,
or submit a forgery `(msg, sig)`. -/
public inductive SaltedFdhQuery (M Salt X State : Type) where
  /-- Request a signature on `msg`, passing `nextState` to the next round. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : SaltedFdhSig Salt X)

/-- Salted Full-Domain Hash signing: outputs `(a, (f pk).symm (H (a, m)))`. -/
@[expose] public def saltedFdhSign {PK Salt M X : Type} (f : PK → X ≃ X)
    (H : Salt × M → X) (pk : PK) (a : Salt) (m : M) : SaltedFdhSig Salt X :=
  ⟨a, (f pk).symm (H (a, m))⟩

/-- Salted Full-Domain Hash verification: accepts `sig` on `m` under `(pk, a)` iff
`sig.salt = a` and `fwd pk sig.preimage = H (a, m)`. Uses only the forward map `fwd`. -/
@[expose] public def saltedFdhVerify {PK Salt M X : Type} [DecidableEq Salt] [DecidableEq X]
    (fwd : PK → X → X) (H : Salt × M → X) (pk : PK) (a : Salt) (m : M)
    (sig : SaltedFdhSig Salt X) : Bool :=
  decide (sig.salt = a ∧ fwd pk sig.preimage = H (a, m))

/-- Exact correctness of salted Full-Domain Hash signing and verification. -/
@[simp] public theorem saltedFdhVerify_sign {PK Salt M X : Type} [DecidableEq Salt] [DecidableEq X]
    (f : PK → X ≃ X) (H : Salt × M → X) (pk : PK) (a : Salt) (m : M) :
    saltedFdhVerify (fun pk => f pk) H pk a m (saltedFdhSign f H pk a m) = true := by
  simp [saltedFdhVerify, saltedFdhSign]

/-! ### EUF-CMA and EUF-KOA Experiments and Games -/

/-- Adaptive `r`-signing-query EUF-CMA loop for salted FDH under key `pk` and public salt `a`.
At each round, `B (pk, a, st)` either requests a signature `.sign m st'` (answered with
`(a, (f pk).symm (H (a, m)))` while prepending `m` to `log`) or submits a forgery `.forge m sig`
(accepted iff `m not in log`, `sig.salt = a`, and `f pk sig.preimage = H (a, m)`). -/
@[expose] public noncomputable def saltedFdhLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ℕ → List M → Option (State × SaltedFdhSig Salt X) → ProbOracleComp (fun _ : Salt × M => X) Bool
  | r, log, st => do
    match ← B ⟨pk, a, st⟩ with
    | .forge m sig =>
      let y ← ProbOracleComp.query (a, m)
      return decide (m ∉ log ∧ sig.salt = a ∧ f pk sig.preimage = y)
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (a, m)
        saltedFdhLoop f pk a B r' (m :: log) (some (st', ⟨a, (f pk).symm y⟩))

/-- Salted FDH EUF-CMA experiment with `q` adaptive signing queries: samples uniform `pk <- PK`
and uniform public salt `a <- Salt`, then runs `saltedFdhLoop f pk a B q [] none`. -/
@[expose] public noncomputable def saltedFdhExp {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (f : PK → X ≃ X) (q : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ProbOracleComp (fun _ : Salt × M => X) Bool := do
  let pk ← ProbOracleComp.sample ($ᵗ PK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedFdhLoop f pk a B q [] none

/-- The `AI-ROM` EUF-CMA game for salted FDH with `q` adaptive signing queries. -/
@[expose] public noncomputable def saltedFdhGame {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {S : ℕ} (f : PK → X ≃ X) (q : ℕ)
    (A : AIROMAdversary (Salt × M) X S (SaltedFdhChallenge PK Salt X State)
      (SaltedFdhQuery M Salt X State)) : Game :=
  airomGame (saltedFdhExp f q) A

/-- Key-only attack (`EUF-KOA`, zero signing queries) salted FDH experiment: samples uniform
`pk <- PK` and public salt `a <- Salt`, runs `B (pk, a)` to obtain `(m, sig)`, queries
`H (a, m)`, and accepts iff `sig.salt = a` and `f pk sig.preimage = H (a, m)`. -/
@[expose] public noncomputable def saltedFdhKoaExp {PK Salt M X : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [DecidableEq X]
    (f : PK → X ≃ X)
    (B : PK × Salt → ProbOracleComp (fun _ : Salt × M => X) (M × SaltedFdhSig Salt X)) :
    ProbOracleComp (fun _ : Salt × M => X) Bool := do
  let pk ← ProbOracleComp.sample ($ᵗ PK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let (m, sig) ← B (pk, a)
  let y ← ProbOracleComp.query (a, m)
  return decide (sig.salt = a ∧ f pk sig.preimage = y)

/-- The `AI-ROM` key-only attack (`EUF-KOA`) game for salted FDH. -/
@[expose] public noncomputable def saltedFdhKoaGame {PK Salt M X : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {S : ℕ} (f : PK → X ≃ X)
    (A : AIROMAdversary (Salt × M) X S (PK × Salt) (M × SaltedFdhSig Salt X)) : Game :=
  airomGame (saltedFdhKoaExp f) A

private theorem isQueryBounded_saltedFdhLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X] {T : ℕ}
    (f : PK → X ≃ X) (pk : PK) (a : Salt)
    {B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X)),
      (saltedFdhLoop f pk a B r log st).IsQueryBounded ((r + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedFdhLoop
    refine ((hB ⟨pk, a, st⟩).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | forge m _ => exact (IsQueryBounded.query (a, m)).bind fun _ => .pure _ 0
    | sign _ _ => exact .pure false 1
  | r' + 1, log, st => by
    unfold saltedFdhLoop
    have heq : T + (1 + (r' + 1) * (T + 1)) = (r' + 2) * (T + 1) := by ring
    refine ((hB ⟨pk, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m _ =>
      exact ((IsQueryBounded.query (a, m)).bind fun _ => .pure _ 0).mono (by omega)
    | sign m st' =>
      exact (IsQueryBounded.query (a, m)).bind fun y =>
        isQueryBounded_saltedFdhLoop f pk a hB r' (m :: log) (some (st', ⟨a, (f pk).symm y⟩))

/-- `saltedFdhExp f q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1))`-query
experiment. -/
public theorem isQueryBounded_saltedFdhExp {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X] {q T : ℕ}
    (f : PK → X ≃ X)
    {B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedFdhExp f q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedFdhExp
  simpa using (IsQueryBounded.sample ($ᵗ PK)).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_saltedFdhLoop f pk a hB q [] none

/-- `saltedFdhKoaExp f` lifts a `T`-query key-only adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedFdhKoaExp {PK Salt M X : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (f : PK → X ≃ X)
    {B : PK × Salt → ProbOracleComp (fun _ : Salt × M => X) (M × SaltedFdhSig Salt X)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedFdhKoaExp f B).IsQueryBounded (T + 1) := by
  unfold saltedFdhKoaExp
  simpa using (IsQueryBounded.sample ($ᵗ PK)).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (hB (pk, a)).bind fun p => (IsQueryBounded.query (a, p.1)).bind fun _ => .pure _ 0

/-! ### Trapdoor-Free Bellare-Rogaway Target-Inversion Simulation Game -/

/-- Internal oracle state for the trapdoor-free Bellare-Rogaway target-inversion simulation:
tracks salt-`a` messages already answered (`seen`), the count of fresh salt-`a` RO queries
(`roCount`), and the message (if any) where the uniform target `y` was planted (`planted`). -/
public structure SaltedFdhSimState (M : Type) where
  /-- Messages already queried on salt `a` (via RO or signing). -/
  seen : List M
  /-- Number of distinct fresh salt-`a` RO queries observed so far. -/
  roCount : ℕ
  /-- Message where the challenge target `y` was planted, once `roCount` hits the target index. -/
  planted : Option M

/-- Trapdoor-free Bellare-Rogaway stateful RO handler: uses only the forward map
`fwd : PK -> X -> X` (never any inverse), answers salts `a' != a` from `H0`, answers salt `a`
with `fwd pk (r m)`, and plants the challenge target `y` at the `targetIdx`-th fresh salt-`a`
RO query. -/
@[expose] public def saltedFdhPlantOracle {PK Salt M X : Type}
    [DecidableEq Salt] [DecidableEq M]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (y : X) (targetIdx : ℕ) :
    (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X :=
  fun (a', m) sim =>
    if a' ≠ a then pure (H0 (a', m), sim)
    else match sim.planted with
      | some mt =>
        let sim' := if m ∈ sim.seen then sim
          else ⟨m :: sim.seen, sim.roCount + 1, some mt⟩
        pure (if m = mt then y else fwd pk (r m), sim')
      | none =>
        if m ∈ sim.seen then pure (fwd pk (r m), sim)
        else if sim.roCount = targetIdx then
          pure (y, ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
        else
          pure (fwd pk (r m), ⟨m :: sim.seen, sim.roCount + 1, none⟩)

/-- Trapdoor-free Bellare-Rogaway simulation loop: answers signing queries on `m` with
`(a, r m)` (recording `m` in `seen` without advancing `roCount`) and checks whether `B`'s final
forgery signature preimage inverts `fwd pk` on the uniform target `y`. -/
@[expose] public def saltedFdhSimLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (y : X) (targetIdx : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ℕ → Option (State × SaltedFdhSig Salt X) → SaltedFdhSimState M → ProbComp Bool
  | rem, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩)
        (saltedFdhPlantOracle fwd pk a H0 r y targetIdx)).run sim
    match resp with
    | .forge _ sig => return decide (fwd pk sig.preimage = y)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let sim'' : SaltedFdhSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
        saltedFdhSimLoop fwd pk a H0 r y targetIdx B rem' (some (st', ⟨a, r m⟩)) sim''

/-- Trapdoor-free Bellare-Rogaway target-inversion game for adaptive EUF-CMA salted FDH: embeds the
proof-built Bellare-Rogaway inverter (`saltedFdhSimLoop` and `saltedFdhPlantOracle`) using only the
forward map `fwd : PK -> X -> X` (no inverse), samples uniform `pk <- PK`, uniform target `y <- X`,
uniform salt `a <- Salt`, base oracle `H0 <- O.toPMF`, uniform preimage table `r <- M -> X`, and
uniform target-query index `i <- Fin ((q + 1) * T)`, and runs `saltedFdhSimLoop`. Returns
`PMF.pure false` when `(q + 1) * T = 0`. Carries no adversary efficiency class or inverter
efficiency witness, so bounding it directly is a reduction step rather than a standalone TDP/OWP
hardness assumption. -/
@[expose] public noncomputable def saltedFdhTargetInvertGame {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {P : ℕ} (fwd : PK → X → X) (q T : ℕ) (O : BitFixingOracle (Salt × M) X P)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) : Game :=
  if hQ : 0 < (q + 1) * T then
    haveI : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
    (PMF.uniformOfFintype PK).bind fun pk =>
      (PMF.uniformOfFintype X).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (uniformOracle M X).bind fun r =>
              (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun idx =>
                ProbComp.eval
                  (saltedFdhSimLoop fwd pk a H0 r y idx.val B q none ⟨[], 0, none⟩)
  else PMF.pure false

/-- Trapdoor-free Bellare-Rogaway target-inversion game for key-only (`EUF-KOA`) salted FDH. -/
@[expose] public noncomputable def saltedFdhKoaTargetInvertGame {PK Salt M X : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {P : ℕ} (fwd : PK → X → X) (T : ℕ) (O : BitFixingOracle (Salt × M) X P)
    (B : PK × Salt → ProbOracleComp (fun _ : Salt × M => X) (M × SaltedFdhSig Salt X)) : Game :=
  saltedFdhTargetInvertGame (State := Unit) fwd 0 T O
    fun c => B (c.pk, c.salt) >>= fun p => pure (.forge p.1 p.2)

/-- When `T = 0`, `saltedFdhTargetInvertGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedFdhTargetInvertGame_zero_queries {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {P : ℕ} (fwd : PK → X → X) (q : ℕ) (O : BitFixingOracle (Salt × M) X P)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    saltedFdhTargetInvertGame fwd q 0 O B = PMF.pure false := by
  simp [saltedFdhTargetInvertGame]

/-- Trapdoor-free sanity witness: a constant adversary outputting a fixed `x0` inverts a uniform
target `y <- X` in `saltedFdhTargetInvertGame` with exact probability `1 / |X|` (never `1`). -/
public theorem succProbability_saltedFdhTargetInvertGame_const {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {P q T : ℕ} (hT : 0 < T) (fwd : PK → X → X) (O : BitFixingOracle (Salt × M) X P)
    (m0 : M) (a0 : Salt) (x0 : X) :
    (Game.succProbability (saltedFdhTargetInvertGame (State := State) fwd q T O
      fun _ => pure (.forge m0 ⟨a0, x0⟩)) : ℝ) = 1 / (Fintype.card X : ℝ) := by
  have hQ : 0 < (q + 1) * T := Nat.mul_pos (Nat.succ_pos q) hT
  have : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
  have hsim (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (y : X) (i : ℕ) :
      ProbComp.eval (saltedFdhSimLoop fwd pk a H0 r y i
        (fun _ => pure (SaltedFdhQuery.forge (State := State) m0 ⟨a0, x0⟩))
        q none ⟨[], 0, none⟩) = PMF.pure (decide (fwd pk x0 = y)) := by
    rw [saltedFdhSimLoop]
    simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
  have hinner (pk : PK) :
      ((PMF.uniformOfFintype X).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun _ => O.toPMF.bind fun _ =>
          (uniformOracle M X).bind fun _ =>
            (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun _ =>
              PMF.pure (decide (fwd pk x0 = y))) true = (Fintype.card X : ENNReal)⁻¹ := by
    simp only [PMF.bind_const]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (fwd pk x0)]
    · simp [PMF.uniformOfFintype_apply]
    · intro y _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heq : (saltedFdhTargetInvertGame (State := State) fwd q T O
      fun _ => pure (.forge m0 ⟨a0, x0⟩)) true = (Fintype.card X : ENNReal)⁻¹ := by
    unfold saltedFdhTargetInvertGame
    rw [dite_eq_left hQ]
    simp_rw [hsim]
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Replace the `a`-salt slice of `H0 : Salt x M -> X` with `h : M -> X`. -/
@[expose] public def plantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) : Salt × M → X :=
  fun p => if p.1 = a then h p.2 else H0 p

/-- Extending `h : M -> X` along `m |-> (a, m)` over `H0` agrees with `plantSlice a H0 h`. -/
public theorem extend_eq_plantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) :
    Function.extend (fun m : M => (a, m)) h H0 = plantSlice a H0 h := by
  funext ⟨a', m'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun m : M => (a', m)) := fun _ _ hm => by simpa using hm
    simp [plantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ m : M, (a, m) = (a', m') := by
      rintro ⟨_, hm⟩
      cases hm
      exact ha rfl
    simp [plantSlice, ha, Function.extend_apply' _ _ _ hnot]

end Cslib.Crypto.AIROM.SaltedFDH
