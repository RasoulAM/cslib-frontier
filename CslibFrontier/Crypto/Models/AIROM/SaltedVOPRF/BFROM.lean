/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM

/-!
# Concrete `BF-ROM` Adaptive Pseudorandomness for the Salted VOPRF via a VRF Reduction

This module proves the concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness bound for the salted
VOPRF of `CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs` by an explicit reduction to the salted
VRF of `CslibFrontier.Crypto.Models.AIROM.SaltedVRF`: the trivial-proof VRF specification
`saltedVoprfVrfSpec X G` on inputs `(x, N) : X x G` has the same random-oracle domain as the VOPRF
finalize oracle, and the simulator `saltedVoprfToVrf` samples the VOPRF key `k` itself, translates
every VOPRF request `x` into the VRF input `(x, k * H_in (a, x))`, and answers the VOPRF adversary
from the VRF replies. The real, ideal, and output-hitting VOPRF experiments are proved equal (as
oracle programs) to the corresponding VRF experiments run against the simulator, so
`bfrom_saltedVrf_le` yields the VOPRF bound.

All bounds hold at every boundary `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedVoprfVrfSpec`: trivial-proof VRF specification on `X x G`.
* `Cslib.Crypto.AIROM.saltedVoprfLiftAction`, `Cslib.Crypto.AIROM.saltedVoprfToVrfStep`,
  `Cslib.Crypto.AIROM.saltedVoprfToVrf`: the explicit VOPRF-to-VRF simulator.

## Main results

* `Cslib.Crypto.AIROM.saltedVrfRealExperiment_toVrf`,
  `Cslib.Crypto.AIROM.saltedVrfIdealExperiment_toVrf`,
  `Cslib.Crypto.AIROM.saltedVrfHitExperiment_toVrf`: exact program equalities of the reduction.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedVoprfRealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedVoprfIdealExperiment`: query bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedVoprf_le`: `(P, T)`-`BF-ROM` bound `P / |Salt| + Pr[Hit]`.
* `Cslib.Crypto.AIROM.succProbability_saltedVoprfHit_eq_zero_of_zero_queries`: zero hitting
  probability for every `0`-RO-query adversary.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Trivial-proof salted VRF specification on inputs `X x G` with `PK = SK = Proof = Unit`; its
random-oracle domain is `SaltedVOPRFDomain Salt X G`. -/
@[expose] public def saltedVoprfVrfSpec (X G : Type) : SaltedVRFSpec Unit Unit (X × G) Unit where
  pkOf _ := ()
  prove _ _ := ()
  verifyProof _ _ _ := true
  complete _ _ := rfl
  unique _ _ _ _ _ _ := rfl

section Reduction

variable {Salt X F G Out State : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Lift a VOPRF action under key `k` to a VRF action on the input `(x, k * H_in (a, x))`, storing
the key and the unblinded element in the simulator state. -/
@[expose] public def saltedVoprfLiftAction (hashIn : Salt → X → G) (a : Salt) (k : F) :
    SaltedVRFAction X State → SaltedVRFAction (X × G) (State × F × G)
  | .eval x st => .eval (x, k • hashIn a x) (st, k, k • hashIn a x)
  | .challenge x st => .challenge (x, k • hashIn a x) (st, k, 0)
  | .guess b => .guess b

/-- Later simulator rounds: forward a VRF reply to the VOPRF adversary, restoring the unblinded
element `N` of an evaluation reply from the stored state. -/
@[expose] public def saltedVoprfToVrfStep (g : G) (hashIn : Salt → X → G)
    (B : SaltedVOPRFOnline Salt X G Out State) (a : Salt) :
    (State × F × G) × ((Out × Unit) ⊕ Out) →
      ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out)
        (SaltedVRFAction (X × G) (State × F × G))
  | ((st, k, N), .inl (y, _)) =>
    saltedVoprfLiftAction hashIn a k <$> B (a, k • g, some (st, .inl (y, N)))
  | ((st, k, _), .inr yStar) =>
    saltedVoprfLiftAction hashIn a k <$> B (a, k • g, some (st, .inr yStar))

/-- **VOPRF-to-VRF simulator.** On the first round it samples the VOPRF key `k <- keyGen`, hands
`pk = k * g` to the VOPRF adversary `B`, and translates each request `x` into the VRF input
`(x, k * H_in (a, x))`; later rounds are answered by `saltedVoprfToVrfStep`. -/
@[expose] public noncomputable def saltedVoprfToVrf (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (B : SaltedVOPRFOnline Salt X G Out State) :
    SaltedVRFOnline Salt Unit (X × G) Out Unit (State × F × G)
  | (a, _, none) => do
    let k ← ProbOracleComp.sample keyGen
    saltedVoprfLiftAction hashIn a k <$> B (a, k • g, none)
  | (a, _, some s) => saltedVoprfToVrfStep g hashIn B a s

/-- Simulator state corresponding to a VOPRF state under key `k`. -/
private def liftState (k : F) :
    State × ((Out × G) ⊕ Out) → (State × F × G) × ((Out × Unit) ⊕ Out)
  | (st, .inl (y, N)) => ((st, k, N), .inl (y, ()))
  | (st, .inr yStar) => ((st, k, 0), .inr yStar)

/-- Map a VOPRF loop result to the corresponding VRF loop result under key `k`. -/
private def mapChal (hashIn : Salt → X → G) (a : Salt) (k : F) :
    Bool × Option X → Bool × Option (X × G)
  | (b, chal) => (b, chal.map fun x => (x, k • hashIn a x))

private theorem toVrf_some (g : G) (hashIn : Salt → X → G) (keyGen : ProbComp F)
    (B : SaltedVOPRFOnline Salt X G Out State) (k : F) (a : Salt) (pk : Unit)
    (p : State × ((Out × G) ⊕ Out)) :
    saltedVoprfToVrf g hashIn keyGen B (a, pk, some (liftState k p)) =
      saltedVoprfLiftAction hashIn a k <$> B (a, k • g, some p) := by
  rcases p with ⟨_, ⟨_, _⟩ | _⟩
  · rfl
  · rfl

private theorem mapChal_fst (hashIn : Salt → X → G) (a : Salt) (k : F) (z : Bool × Option X) :
    (mapChal hashIn a k z).1 = z.1 :=
  rfl

/-- The simulator makes exactly the random-oracle queries of the simulated adversary. -/
public theorem isQueryBounded_saltedVoprfToVrf (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) {T : ℕ} {B : SaltedVOPRFOnline Salt X G Out State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (saltedVoprfToVrf g hashIn keyGen B c).IsQueryBounded T := by
  have hmap (k : F) (a : Salt) (c : SaltedVRFInput Salt G Out G State) :
      (saltedVoprfLiftAction hashIn a k <$> B c).IsQueryBounded T := by
    rw [map_eq_bind_pure_comp]
    exact ((hB c).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  rintro ⟨a, _, _ | ⟨⟨st, k, N⟩, ⟨y, _⟩ | yStar⟩⟩
  · exact ((IsQueryBounded.sample keyGen).bind fun k => hmap k a _).mono (by omega)
  · exact hmap k a _
  · exact hmap k a _

variable [DecidableEq X] [DecidableEq G]

private theorem post_eq (g : G) (hashIn : Salt → X → G) (keyGen : ProbComp F)
    (B : SaltedVOPRFOnline Salt X G Out State) (k : F) (a : Salt) (xStar : X) :
    ∀ (r : ℕ) (p : State × ((Out × G) ⊕ Out)),
      saltedVrfPostLoop (saltedVoprfVrfSpec X G) a () (saltedVoprfToVrf g hashIn keyGen B)
          (xStar, k • hashIn a xStar) r (some (liftState k p)) =
        saltedVoprfPostLoop g hashIn a k B xStar r (some p)
  | 0, p => by
    rw [saltedVrfPostLoop, saltedVoprfPostLoop, toVrf_some, bind_map_left]
    exact congrArg (_ >>= ·) (funext fun act => by
      cases act with
      | guess _ => rfl
      | challenge _ _ => rfl
      | eval _ _ => rfl)
  | r + 1, p => by
    rw [saltedVrfPostLoop, saltedVoprfPostLoop, toVrf_some, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | guess b => rfl
    | challenge _ _ => rfl
    | eval x st' =>
      by_cases hx : x = xStar
      · simp [saltedVoprfLiftAction, hx]
      · have hne : (x, k • hashIn a x) ≠ (xStar, k • hashIn a xStar) :=
          fun h => hx (congrArg Prod.fst h)
        simp only [saltedVoprfLiftAction, hne, hx, ↓reduceIte]
        exact congrArg (_ >>= ·) (funext fun y =>
          post_eq g hashIn keyGen B k a xStar r (st', .inl (y, k • hashIn a x)))

private theorem chal_eq [Fintype Out] [Nonempty Out] (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (B : SaltedVOPRFOnline Salt X G Out State) (k : F) (isReal : Bool)
    (a : Salt) (m : ℕ) (log : List X) (x : X) (st' : State) :
    ((if (x, k • hashIn a x) ∈ log.map (fun x => (x, k • hashIn a x)) then pure (false, none)
      else do
        let yStar ←
          if isReal then ProbOracleComp.query (a, (), (x, k • hashIn a x), ())
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedVrfPostLoop (saltedVoprfVrfSpec X G) a ()
          (saltedVoprfToVrf g hashIn keyGen B) (x, k • hashIn a x) m
          (some ((st', k, 0), .inr yStar))
        pure (b, some (x, k • hashIn a x))) :
      ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) (Bool × Option (X × G))) =
    mapChal hashIn a k <$> (if x ∈ log then pure (false, none)
      else do
        let yStar ←
          if isReal then ProbOracleComp.query (a, (), (x, k • hashIn a x), ())
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedVoprfPostLoop g hashIn a k B x m (some (st', .inr yStar))
        pure (b, some x)) := by
  have hm : (x, k • hashIn a x) ∈ log.map (fun x => (x, k • hashIn a x)) ↔ x ∈ log := by simp
  by_cases hx : x ∈ log
  · simp [hm, hx, mapChal]
  · simp only [hm, hx, ↓reduceIte]
    have hpost (yStar : Out) :
        (saltedVrfPostLoop (saltedVoprfVrfSpec X G) a () (saltedVoprfToVrf g hashIn keyGen B)
            (x, k • hashIn a x) m (some ((st', k, 0), .inr yStar)) >>= fun b =>
            pure (b, some (x, k • hashIn a x))) =
          mapChal hashIn a k <$>
            (saltedVoprfPostLoop g hashIn a k B x m (some (st', .inr yStar)) >>= fun b =>
              pure (b, some x)) := by
      rw [map_bind, ← post_eq g hashIn keyGen B k a x m (st', .inr yStar)]
      exact congrArg (_ >>= ·) (funext fun b => by simp [mapChal])
    cases isReal with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, map_bind, hpost]
    | true => simp only [↓reduceIte, map_bind, hpost]

private theorem track_eq [Fintype Out] [Nonempty Out] (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (B : SaltedVOPRFOnline Salt X G Out State) (k : F) (isReal : Bool)
    (a : Salt) :
    ∀ (r : ℕ) (log : List X) (p : State × ((Out × G) ⊕ Out)),
      saltedVrfTrackLoop (saltedVoprfVrfSpec X G) isReal a () (saltedVoprfToVrf g hashIn keyGen B) r
          (log.map fun x => (x, k • hashIn a x)) (some (liftState k p)) =
        mapChal hashIn a k <$> saltedVoprfTrackLoop g hashIn isReal a k B r log (some p)
  | 0, log, p => by
    rw [saltedVrfTrackLoop, saltedVoprfTrackLoop, toVrf_some, bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | guess b => simp [saltedVoprfLiftAction, mapChal]
    | eval _ _ => simp [saltedVoprfLiftAction, mapChal]
    | challenge x st' => exact chal_eq g hashIn keyGen B k isReal a 0 log x st'
  | r' + 1, log, p => by
    rw [saltedVrfTrackLoop, saltedVoprfTrackLoop, toVrf_some, bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | guess b => simp [saltedVoprfLiftAction, mapChal]
    | challenge x st' => exact chal_eq g hashIn keyGen B k isReal a (r' + 1) log x st'
    | eval x st' =>
      rw [map_bind]
      exact congrArg (_ >>= ·) (funext fun y =>
        track_eq g hashIn keyGen B k isReal a r' (x :: log) (st', .inl (y, k • hashIn a x)))

private theorem track_none_eq [Fintype Out] [Nonempty Out] (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (B : SaltedVOPRFOnline Salt X G Out State) (isReal : Bool) (a : Salt)
    (r : ℕ) :
    saltedVrfTrackLoop (saltedVoprfVrfSpec X G) isReal a () (saltedVoprfToVrf g hashIn keyGen B) r
        [] none =
      ProbOracleComp.sample keyGen >>= fun k =>
        mapChal hashIn a k <$> saltedVoprfTrackLoop g hashIn isReal a k B r [] none := by
  cases r with
  | zero =>
    rw [saltedVrfTrackLoop]
    refine (bind_assoc _ _ _).trans (congrArg (_ >>= ·) (funext fun k => ?_))
    rw [saltedVoprfTrackLoop, bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | guess b => simp [saltedVoprfLiftAction, mapChal]
    | eval _ _ => simp [saltedVoprfLiftAction, mapChal]
    | challenge x st' => exact chal_eq g hashIn keyGen B k isReal a 0 [] x st'
  | succ r' =>
    rw [saltedVrfTrackLoop]
    refine (bind_assoc _ _ _).trans (congrArg (_ >>= ·) (funext fun k => ?_))
    rw [saltedVoprfTrackLoop, bind_map_left, map_bind]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | guess b => simp [saltedVoprfLiftAction, mapChal]
    | challenge x st' => exact chal_eq g hashIn keyGen B k isReal a (r' + 1) [] x st'
    | eval x st' =>
      rw [map_bind]
      exact congrArg (_ >>= ·) (funext fun y =>
        track_eq g hashIn keyGen B k isReal a r' [x] (st', .inl (y, k • hashIn a x)))

variable [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out]

/-- **Reduction (real).** The real VRF experiment run against the simulator is the real VOPRF
experiment. -/
public theorem saltedVrfRealExperiment_toVrf (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (B : SaltedVOPRFOnline Salt X G Out State) :
    saltedVrfRealExperiment (saltedVoprfVrfSpec X G) (pure ()) q
        (saltedVoprfToVrf g hashIn keyGen B) =
      saltedVoprfRealExperiment g hashIn keyGen q B := by
  simp only [saltedVrfRealExperiment, saltedVoprfRealExperiment, sample_pure, pure_bind,
    track_none_eq, map_bind, Functor.map_map, mapChal_fst]

/-- **Reduction (ideal).** The ideal VRF experiment run against the simulator is the ideal VOPRF
experiment. -/
public theorem saltedVrfIdealExperiment_toVrf (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (B : SaltedVOPRFOnline Salt X G Out State) :
    saltedVrfIdealExperiment (saltedVoprfVrfSpec X G) (pure ()) q
        (saltedVoprfToVrf g hashIn keyGen B) =
      saltedVoprfIdealExperiment g hashIn keyGen q B := by
  simp only [saltedVrfIdealExperiment, saltedVoprfIdealExperiment, sample_pure, pure_bind,
    track_none_eq, map_bind, Functor.map_map, mapChal_fst]

/-- **Reduction (hitting).** The VRF proof-hitting experiment run against the simulator is the
VOPRF output-hitting experiment. -/
public theorem saltedVrfHitExperiment_toVrf [DecidableEq Salt] (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (B : SaltedVOPRFOnline Salt X G Out State) :
    saltedVrfHitExperiment (saltedVoprfVrfSpec X G) (pure ()) q
        (saltedVoprfToVrf g hashIn keyGen B) =
      saltedVoprfHitExperiment g hashIn keyGen q B := by
  simp only [saltedVrfHitExperiment, saltedVoprfHitExperiment, sample_pure, pure_bind,
    track_none_eq, simulateState_bind, simulateState_sample, simulateState_map]
  refine congrArg (_ >>= ·) (funext fun a => ?_)
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_map, bind_assoc, pure_bind,
    bind_map_left]
  refine congrArg (_ >>= ·) (funext fun k => congrArg (_ >>= ·) (funext fun z => ?_))
  obtain ⟨⟨b, chal⟩, log⟩ := z
  cases chal with
  | none => rfl
  | some _ => rfl

end Reduction

/-! ### Query Bounds -/

section QueryBounds

variable {Salt X F G Out State : Type} [Field F] [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq X] [Fintype Out] [Nonempty Out]

/-- Query bound for `saltedVoprfRealExperiment`: `(q + 2) * T + (q + 1)` total queries. -/
public theorem isQueryBounded_saltedVoprfRealExperiment {q T : ℕ} (g : G)
    (hashIn : Salt → X → G) (keyGen : ProbComp F) {B : SaltedVOPRFOnline Salt X G Out State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVoprfRealExperiment g hashIn keyGen q B).IsQueryBounded ((q + 2) * T + (q + 1)) := by
  classical
  rw [← saltedVrfRealExperiment_toVrf]
  exact isQueryBounded_saltedVrfRealExperiment _ _
    (isQueryBounded_saltedVoprfToVrf g hashIn keyGen hB)

/-- Query bound for `saltedVoprfIdealExperiment`: `(q + 2) * T + q` total queries. -/
public theorem isQueryBounded_saltedVoprfIdealExperiment {q T : ℕ} (g : G)
    (hashIn : Salt → X → G) (keyGen : ProbComp F) {B : SaltedVOPRFOnline Salt X G Out State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVoprfIdealExperiment g hashIn keyGen q B).IsQueryBounded ((q + 2) * T + q) := by
  classical
  rw [← saltedVrfIdealExperiment_toVrf]
  exact isQueryBounded_saltedVrfIdealExperiment _ _
    (isQueryBounded_saltedVoprfToVrf g hashIn keyGen hB)

end QueryBounds

/-! ### Main `BF-ROM` Bound and Zero-Query Lemma -/

section MainBFROM

variable {Salt X F G Out State : Type} [Field F] [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X]
  [Fintype G] [DecidableEq G] [Fintype Out] [Nonempty Out]

/-- **BF-ROM Salted VOPRF Adaptive Pseudorandomness Bound.** For every key generator, input hash
`H_in`, and online adversary with adaptive pre- and post-challenge evaluation queries, the
`(P, T)`-`BF-ROM` advantage is at most `P / |Salt|` plus the output-hitting probability. Holds at
all boundaries `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedVoprf_le {P q : ℕ}
    (O : BitFixingOracle (SaltedVOPRFDomain Salt X G) Out P) (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (B : SaltedVOPRFOnline Salt X G Out State) :
    (Game.advantage (bfromGame O (saltedVoprfRealExperiment g hashIn keyGen q) B)
      (bfromGame O (saltedVoprfIdealExperiment g hashIn keyGen q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability
          (bfromGame O (saltedVoprfHitExperiment g hashIn keyGen q) B) : ℝ) := by
  have h := bfrom_saltedVrf_le (q := q) O (saltedVoprfVrfSpec X G) (pure ())
    (saltedVoprfToVrf g hashIn keyGen B)
  simpa only [bfromGame, saltedVrfRealExperiment_toVrf, saltedVrfIdealExperiment_toVrf,
    saltedVrfHitExperiment_toVrf] using h

/-- Any `0`-RO-query online adversary has zero output-hitting probability, for every number `q`
of adaptive evaluation queries. -/
public theorem succProbability_saltedVoprfHit_eq_zero_of_zero_queries {P q : ℕ}
    (O : BitFixingOracle (SaltedVOPRFDomain Salt X G) Out P) (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) {B : SaltedVOPRFOnline Salt X G Out State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedVoprfHitExperiment g hashIn keyGen q) B) = 0 := by
  have h := succProbability_saltedVrfHit_eq_zero_of_zero_queries (q := q) O
    (saltedVoprfVrfSpec X G) (pure ()) (isQueryBounded_saltedVoprfToVrf g hashIn keyGen hB)
  simpa only [bfromGame, saltedVrfHitExperiment_toVrf] using h

end MainBFROM

end Cslib.Crypto.AIROM
