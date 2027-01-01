/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Probability.PMF.Bind

/-!
# Salted Random-Oracle Fiat-Shamir NIZK: Definitions

An abstract three-move Sigma protocol `sp : SigmaProtocol Wit Stmt Com Chal Resp` (from
`Cslib.Crypto.Protocols.SigmaProtocol`) with a `ProbComp` commitment sampler `sampleCommit`
realizing `sp.commit` is compiled into a non-interactive argument with the salted Fiat-Shamir
challenge `c = H (a, (x, com))` for a public salt `a : Salt` and a random oracle
`H : Salt × (Stmt × Com) → Chal`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedNIZK.UniqueBadChallenge`: for every false statement `x ∉ L` and
  commitment `com`, at most one challenge `bad x com` admits an accepting response.
* `Cslib.Crypto.AIROM.SaltedNIZK.fsProve`, `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify`: salted
  Fiat-Shamir prover and verifier against a fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedNIZK.nizkSoundExp`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkSoundGame`:
  adaptive soundness experiment (the adversary picks a false statement after seeing the salt) and
  its `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedNIZK.NizkZkAction`, `Cslib.Crypto.AIROM.SaltedNIZK.NizkZkOnline`,
  `Cslib.Crypto.AIROM.SaltedNIZK.NizkZkAdversary`,
  `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkRealExp`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkSimExp`,
  `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkRealGame`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkZkSimGame`:
  adaptive multi-theorem zero-knowledge experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.exists_uniqueBadChallenge_of_specialSoundness`: `2`-special
  soundness implies a unique bad challenge on false statements.
* `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve`,
  `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve_prob`: exact completeness of the compiled
  argument.
* `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkSoundExp`,
  `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkRealExp`,
  `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkSimExp`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Crypto.Protocols Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Wit Stmt Com Chal Resp Salt : Type}

/-- Unique bad challenge (special soundness for false statements): for `x ∉ L` and every first
message `com`, an accepting transcript forces the challenge to equal `bad x com`. -/
@[expose] public def UniqueBadChallenge (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (L : Set Stmt) (bad : Stmt → Com → Chal) : Prop :=
  ∀ x com c resp, x ∉ L → sp.verify x com c resp = true → c = bad x com

/-- Any `2`-special-sound Sigma protocol with nonempty challenge space admits a unique bad
challenge on the complement of its witness language `{x | ∃ w, R w x}`. -/
public theorem exists_uniqueBadChallenge_of_specialSoundness [Nonempty Chal]
    {sp : SigmaProtocol Wit Stmt Com Chal Resp} {W : Type*} {R : W → Stmt → Prop}
    {extract : Stmt → Com → Chal → Resp → Chal → Resp → W}
    (h : sp.SpecialSoundness R extract) :
    ∃ bad : Stmt → Com → Chal, UniqueBadChallenge sp {x | ∃ w, R w x} bad := by
  classical
  refine ⟨fun x com => if hEx : ∃ c resp, sp.Accepts x com c resp then hEx.choose else
      Classical.arbitrary Chal, fun x com c resp hx hacc => ?_⟩
  have hEx : ∃ c resp, sp.Accepts x com c resp := ⟨c, resp, hacc⟩
  dsimp only
  rw [dite_eq_left hEx]
  by_contra hne
  obtain ⟨resp', hresp'⟩ := hEx.choose_spec
  exact hx (h.exists_witness hne hacc hresp')

/-- Salted Fiat-Shamir prover against a fixed oracle `H` using commitment and prover state
`ts : Com × sp.State`. -/
@[expose] public def fsProve (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (H : Salt × (Stmt × Com) → Chal) (a : Salt) (w : Wit) (x : Stmt) (ts : Com × sp.State) :
    Com × Resp :=
  (ts.1, sp.respond w x ts.2 (H (a, (x, ts.1))))

/-- Salted Fiat-Shamir verifier against a fixed oracle `H`. -/
@[expose] public def fsVerify (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (H : Salt × (Stmt × Com) → Chal) (a : Salt) (x : Stmt) : Com × Resp → Bool
  | (com, resp) => sp.verify x com (H (a, (x, com))) resp

/-- Exact completeness of the salted Fiat-Shamir compilation for every oracle, salt, and supported
commitment/state pair. -/
public theorem fsVerify_fsProve {sp : SigmaProtocol Wit Stmt Com Chal Resp}
    {R : Wit → Stmt → Prop} (hsp : sp.Complete R) (H : Salt × (Stmt × Com) → Chal) (a : Salt)
    {w : Wit} {x : Stmt} (hwx : R w x) {ts : Com × sp.State} (hts : ts ∈ (sp.commit w x).support) :
    fsVerify sp H a x (fsProve sp H a w x ts) = true :=
  hsp.accepts_of_mem_support_commit hwx hts _

/-- Probabilistic completeness of the salted Fiat-Shamir compilation using a realized commitment
sampler `sampleCommit`. -/
public theorem fsVerify_fsProve_prob {sp : SigmaProtocol Wit Stmt Com Chal Resp}
    {R : Wit → Stmt → Prop} (hsp : sp.Complete R)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit) (H : Salt × (Stmt × Com) → Chal) (a : Salt)
    {w : Wit} {x : Stmt} (hwx : R w x) :
    ProbComp.eval (do
      let ts ← sampleCommit w x
      return fsVerify sp H a x (fsProve sp H a w x ts)) = PMF.pure true := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, hcommit w x]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ts hts =>
    congrArg PMF.pure (fsVerify_fsProve hsp H a hwx hts)).trans (PMF.bind_const _ _)

/-- Salted correlation-hitting check: run `p`, query `H (a, key o)` on its output, and accept iff
`win o` holds for the returned challenge. -/
@[expose] public noncomputable def corrHit {D α : Type} (a : Salt) (key : α → D)
    (win : α → Chal → Bool) (p : ProbOracleComp (fun _ : Salt × D => Chal) α) :
    ProbOracleComp (fun _ : Salt × D => Chal) Bool := do
  let o ← p
  let c ← ProbOracleComp.query (a, key o)
  return win o c

/-- Statement/first-message key of a forged proof `(x, com, resp)`. -/
@[expose] public def forgeKey : Stmt × Com × Resp → Stmt × Com
  | (x, com, _) => (x, com)

/-- Soundness winning predicate: the statement is false and the transcript verifies. -/
@[expose] public def forgeWin (sp : SigmaProtocol Wit Stmt Com Chal Resp) (L : Set Stmt)
    [DecidablePred (· ∈ L)] : Stmt × Com × Resp → Chal → Bool
  | (x, com, resp), c => decide (x ∉ L ∧ sp.verify x com c resp = true)

/-- Adaptive soundness experiment: sample a uniform salt `a`, let `B a` output `(x, com, resp)`,
query `c = H (a, (x, com))`, and accept iff `x ∉ L` and `verify x com c resp`. -/
@[expose] public noncomputable def nizkSoundExp [Fintype Salt] [Nonempty Salt]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp) (L : Set Stmt) [DecidablePred (· ∈ L)]
    (B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp)) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  corrHit a forgeKey (forgeWin sp L) (B a)

/-- `AI-ROM` adaptive soundness game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkSoundGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com] [Fintype Chal]
    [Nonempty Chal] {S : ℕ} (sp : SigmaProtocol Wit Stmt Com Chal Resp) (L : Set Stmt)
    [DecidablePred (· ∈ L)]
    (A : AIROMAdversary (Salt × (Stmt × Com)) Chal S Salt (Stmt × Com × Resp)) : Game :=
  airomGame (nizkSoundExp sp L) A

/-- The soundness experiment adds exactly one oracle query to the adversary's budget. -/
public theorem isQueryBounded_nizkSoundExp [Fintype Salt] [Nonempty Salt]
    {sp : SigmaProtocol Wit Stmt Com Chal Resp} {L : Set Stmt} [DecidablePred (· ∈ L)] {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp)}
    (hB : ∀ a, (B a).IsQueryBounded T) : (nizkSoundExp sp L B).IsQueryBounded (T + 1) := by
  unfold nizkSoundExp corrHit
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- Under a unique bad challenge, every accepting soundness outcome hits `bad` at its key. -/
public theorem forgeWin_eq_bad {sp : SigmaProtocol Wit Stmt Com Chal Resp} {L : Set Stmt}
    [DecidablePred (· ∈ L)] {bad : Stmt → Com → Chal} (hbad : UniqueBadChallenge sp L bad) :
    ∀ o c, forgeWin sp L o c = true → c = Function.uncurry bad (forgeKey o)
  | (x, com, resp), c, h => by
    simp only [forgeWin, decide_eq_true_eq] at h
    exact hbad x com c resp h.1 h.2

/-! ### Adaptive Multi-Theorem Zero-Knowledge Experiments and Games -/

/-- Action returned by an adaptive zero-knowledge distinguisher with private state `State`: either
request a proof for `(w, x)` carrying next state `st`, or output a final distinguishing bit `b`.
-/
public inductive NizkZkAction (Wit Stmt State : Type) : Type
  /-- Request a proof for `(w, x)` with next adversary state `st`. -/
  | prove (w : Wit) (x : Stmt) (st : State)
  /-- Terminate with distinguishing bit `b`. -/
  | done (b : Bool)

/-- Online distinguisher callback type for the adaptive salted NIZK zero-knowledge experiment. -/
public abbrev NizkZkOnline (Salt Wit Stmt Com Chal Resp State : Type) : Type :=
  Salt × Option (State × Option (Com × Resp)) →
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (NizkZkAction Wit Stmt State)

/-- `(S, T)`-`AI-ROM` distinguisher type for adaptive salted NIZK zero-knowledge games. -/
public abbrev NizkZkAdversary (Salt Wit Stmt Com Chal Resp State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × (Stmt × Com)) Chal S
    (Salt × Option (State × Option (Com × Resp))) (NizkZkAction Wit Stmt State)

/-- Real `r`-prove-query loop for salted Fiat-Shamir zero knowledge under salt `a`. Valid prove
requests (`valid w x = true`) receive an honest proof using `sampleCommit` and `H`; invalid
requests receive `none`. -/
@[expose] public noncomputable def nizkZkRealLoop {Wit Stmt Com Chal Resp Salt State : Type}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (a : Salt)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) →
      ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool
  | 0, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st => do
    match ← B (a, st) with
    | .done b => pure b
    | .prove w x st' =>
      if valid w x then do
        let ts ← ProbOracleComp.sample (sampleCommit w x)
        let c ← ProbOracleComp.query (a, (x, ts.1))
        nizkZkRealLoop sp sampleCommit valid a B r'
          (some (st', some (ts.1, sp.respond w x ts.2 c)))
      else
        nizkZkRealLoop sp sampleCommit valid a B r' (some (st', none))

/-- Adaptive `q`-prove-query real zero-knowledge experiment for salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkRealExp {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (q : ℕ)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  nizkZkRealLoop sp sampleCommit valid a B q none

/-- Stateful oracle handler programming the `a`-slice locally from `tbl` while forwarding all
other queries to the outer oracle. -/
@[expose] public noncomputable def nizkZkProgHandler {Salt Stmt Com Chal : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] (a : Salt) :
    (Salt × (Stmt × Com)) →
      StateT (List ((Stmt × Com) × Chal)) (ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal))
        Chal
  | (a', y), tbl =>
    if a' = a then
      match tbl.lookup y with
      | some c => pure (c, tbl)
      | none => ProbOracleComp.query (a, y) >>= fun c => pure (c, tbl)
    else
      ProbOracleComp.query (a', y) >>= fun c => pure (c, tbl)

/-- Simulated `r`-prove-query loop for salted Fiat-Shamir zero knowledge under salt `a`. Valid
prove requests (`valid w x = true`) run the witness-free simulator `sim x c` for fresh uniform
`c` and prepend `((x, com), c)` to the local programming table `tbl` (overwrite semantics). -/
@[expose] public noncomputable def nizkZkSimLoop {Wit Stmt Com Chal Resp Salt State : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (a : Salt)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) → List ((Stmt × Com) × Chal) →
      ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool
  | 0, st, tbl => do
    let (act, _) ← (simulateState (nizkZkProgHandler a) (B (a, st))).run tbl
    match act with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st, tbl => do
    let (act, tbl') ← (simulateState (nizkZkProgHandler a) (B (a, st))).run tbl
    match act with
    | .done b => pure b
    | .prove w x st' =>
      if valid w x then do
        let c ← ProbOracleComp.sample ($ᵗ Chal)
        let prf ← ProbOracleComp.sample (sim x c)
        nizkZkSimLoop valid sim a B r' (some (st', some prf)) (((x, prf.1), c) :: tbl')
      else
        nizkZkSimLoop valid sim a B r' (some (st', none)) tbl'

/-- Adaptive `q`-prove-query simulated zero-knowledge experiment for salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkSimExp {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (q : ℕ)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  nizkZkSimLoop valid sim a B q none []

/-- `AI-ROM` real adaptive zero-knowledge game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkRealGame {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    {S : ℕ} (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (q : ℕ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State S) : Game :=
  airomGame (nizkZkRealExp sp sampleCommit valid q) A

/-- `AI-ROM` simulated adaptive zero-knowledge game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkZkSimGame {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    {S : ℕ} (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (q : ℕ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State S) : Game :=
  airomGame (nizkZkSimExp valid sim q) A

private theorem isQueryBounded_nizkZkRealLoop {Wit Stmt Com Chal Resp Salt State : Type}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (a : Salt)
    {B : NizkZkOnline Salt Wit Stmt Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st, (nizkZkRealLoop sp sampleCommit valid a B r st).IsQueryBounded ((r + 1) * T + r)
  | 0, st => by
    unfold nizkZkRealLoop
    exact ((hB (a, st)).bind (m := 0) fun act => by
      cases act
      · exact .pure _ 0
      · exact .pure _ 0).mono (by omega)
  | r' + 1, st => by
    unfold nizkZkRealLoop
    refine ((hB (a, st)).bind (m := 1 + ((r' + 1) * T + r')) fun act => ?_).mono (by
      have h : (r' + 1 + 1) * T + (r' + 1) = T + (1 + ((r' + 1) * T + r')) := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      omega)
    cases act with
    | done b => exact .pure b _
    | prove w x st' =>
      by_cases hv : valid w x = true
      · simp only [hv, ↓reduceIte]
        exact ((IsQueryBounded.sample (sampleCommit w x)).bind fun ts =>
          (IsQueryBounded.query (a, (x, ts.1))).bind fun _ =>
            isQueryBounded_nizkZkRealLoop sp sampleCommit valid a hB r' _).mono (by omega)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact (isQueryBounded_nizkZkRealLoop sp sampleCommit valid a hB r' _).mono (by omega)

private theorem isQueryBounded_nizkZkProgHandler {Salt Stmt Com Chal : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] (a : Salt)
    (q : Salt × (Stmt × Com)) (tbl : List ((Stmt × Com) × Chal)) :
    (nizkZkProgHandler a q tbl).IsQueryBounded 1 := by
  rcases q with ⟨a', y⟩
  dsimp only [nizkZkProgHandler]
  split_ifs
  · cases tbl.lookup y
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem isQueryBounded_nizkZkSimLoop {Wit Stmt Com Chal Resp Salt State : Type}
    [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (a : Salt)
    {B : NizkZkOnline Salt Wit Stmt Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st tbl, (nizkZkSimLoop valid sim a B r st tbl).IsQueryBounded ((r + 1) * T)
  | 0, st, tbl => by
    unfold nizkZkSimLoop
    have hs := simulateState_isQueryBounded (nizkZkProgHandler a)
      (isQueryBounded_nizkZkProgHandler a) (hB (a, st)) tbl
    exact (hs.bind (m := 0) fun p => by
      dsimp only
      cases p.1
      · exact .pure _ 0
      · exact .pure _ 0).mono (by simp)
  | r' + 1, st, tbl => by
    unfold nizkZkSimLoop
    have hs := simulateState_isQueryBounded (nizkZkProgHandler a)
      (isQueryBounded_nizkZkProgHandler a) (hB (a, st)) tbl
    refine (hs.bind (m := (r' + 1) * T) fun p => ?_).mono (by
      have h : (r' + 1 + 1) * T = 1 * T + (r' + 1) * T := by ring
      omega)
    dsimp only
    cases p.1 with
    | done b => exact .pure b _
    | prove w x st' =>
      by_cases hv : valid w x = true
      · simp only [hv, ↓reduceIte]
        simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Chal)).bind fun c =>
          (IsQueryBounded.sample (sim x c)).bind fun _ =>
            isQueryBounded_nizkZkSimLoop valid sim a hB r' _ _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact isQueryBounded_nizkZkSimLoop valid sim a hB r' _ _

/-- `nizkZkRealExp` lifts a per-round `T`-query distinguisher to `(q + 1) * T + q` queries. -/
public theorem isQueryBounded_nizkZkRealExp {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (q : ℕ)
    {B : NizkZkOnline Salt Wit Stmt Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (nizkZkRealExp sp sampleCommit valid q B).IsQueryBounded ((q + 1) * T + q) := by
  unfold nizkZkRealExp
  simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_nizkZkRealLoop sp sampleCommit valid a hB q none

/-- `nizkZkSimExp` lifts a per-round `T`-query distinguisher to `(q + 1) * T` queries. -/
public theorem isQueryBounded_nizkZkSimExp {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) (q : ℕ)
    {B : NizkZkOnline Salt Wit Stmt Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (nizkZkSimExp valid sim q B).IsQueryBounded ((q + 1) * T) := by
  unfold nizkZkSimExp
  simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_nizkZkSimLoop valid sim a hB q none []

end Cslib.Crypto.AIROM.SaltedNIZK
