/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Blind
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` and `AI-ROM` Security Bounds for Salted RO Sector-Tweakable Stream Encryption

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `q`-sector
`IND$-CPA` and left-vs-right `IND-CPA` bounds and asymptotic `Negligible` corollaries for the
distinct-tweak salted random-oracle sector-tweakable stream encryption scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs`.

Both the uncurried block-level `BF-ROM` bounds and the curried sector-level `BF-ROM` bounds are
direct instantiations of the unified parameterized engine in
`CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Blind`, yielding zero tweak-collision error and
zero dependence on the sector length `L`. A compact private currying bridge lifts uncurried
`AI-ROM` adversaries to `Salt × K × Tweak -> Sector L m` with unchanged per-round query bound `T`
and experiment query count `(q + 1) * T + q`, and the square-root and asymptotic corollaries reuse
`airom_sqrt_of_exp_le` and `airom_asymp_step` from `CslibFrontier.Crypto.Models.AIROM.SaltedSlice`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSectorEnc.bfrom_realRand_le`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.bfrom_lr_le`: concrete `(P, T)`-`BF-ROM` bounds valid at all
  boundaries `P = 0, T = 0, q = 0, L = 0`.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.airom_realRand_le`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.airom_realRand_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.airom_lr_le`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.airom_lr_le_sqrt`: concrete `(S, T)`-`AI-ROM` bounds
  independent of `L`.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.negligible_airom_realRand`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.negligible_airom_lr`: sharp `Filter.Eventually` asymptotic
  lifts without `hSalt` or `PolynomiallyBounded L`.
-/

namespace Cslib.Crypto.AIROM.SaltedSectorEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Private `AI-ROM` Currying Bridge -/

section CurryBridge

variable {Salt K Tweak Req State : Type} {L m : ℕ}

private def curryOracleEquiv :
    (Domain Salt K Tweak L → BitString m) ≃ (Salt × K × Tweak → Sector L m) where
  toFun H x i := match x with
    | (a, k, tw) => H (a, k, tw, i)
  invFun H' x := match x with
    | (a, k, tw, i) => H' (a, k, tw) i
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def curryProg {α : Type}
    (p : ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) α) :
    ProbOracleComp (fun _ : Salt × K × Tweak => Sector L m) α :=
  p.substitute fun q =>
    match q with
    | .inl d => OracleComp.query (Sum.inl d)
    | .inr (a, k, tw, i) => ProbOracleComp.query (a, k, tw) >>= fun blk => pure (blk i)

private theorem curryProg_query_inr_bind {α : Type} (a : Salt) (k : K) (tw : Tweak) (i : Fin L)
    (cont : BitString m → ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) α) :
    curryProg (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (a, k, tw, i))) cont) =
      ProbOracleComp.query (a, k, tw) >>= fun blk => curryProg (cont (blk i)) := by
  unfold curryProg
  rw [OracleComp.substitute_bind, OracleComp.substitute_query]
  exact bind_assoc (m := ProbOracleComp (fun _ : Salt × K × Tweak => Sector L m))
    (ProbOracleComp.query (a, k, tw)) (fun blk => pure (blk i)) _

private theorem curryProg_query_inl_bind {α : Type} (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) α) :
    curryProg (PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont) =
      OracleComp.query (Sum.inl d) >>= fun c => curryProg (cont c) := by
  unfold curryProg
  rw [OracleComp.substitute_bind, OracleComp.substitute_query]
  rfl

private theorem isQueryBounded_curryProg {α : Type} {T : ℕ}
    {p : ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) α}
    (hp : p.IsQueryBounded T) : (curryProg p).IsQueryBounded T := by
  induction hp with
  | pure v n => exact .pure v n
  | liftBind q cont n _ ih =>
    cases q with
    | inl d =>
      exact (OracleComp.IsCostBounded.liftBind (Sum.inl d)
        (fun c => curryProg (cont c)) n ih).mono (by simp)
    | inr x =>
      rcases x with ⟨a, k, tw, i⟩
      have hbind : curryProg (OracleComp.query (Sum.inr (a, k, tw, i)) >>= cont) =
          ProbOracleComp.query (a, k, tw) >>= fun blk => curryProg (cont (blk i)) :=
        curryProg_query_inr_bind a k tw i cont
      rw [hbind]
      exact ((IsQueryBounded.query (a, k, tw)).bind fun blk => ih (blk i)).mono
        (le_of_eq (add_comm 1 n))

private theorem run_curryProg {α : Type}
    (H' : Salt × K × Tweak → Sector L m)
    (p : ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) α) :
    (curryProg p).run (fun x => pure (H' x)) =
      p.run (fun x => pure (curryOracleEquiv.symm H' x)) := by
  induction p using OracleComp.induction with
  | pure v => rfl
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      rw [curryProg_query_inl_bind d cont]
      change ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= fun c => curryProg (cont c)) _ =
        ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) _
      rw [run_bind, run_bind]
      exact congrArg (_ >>= ·) (funext ih)
    | inr x =>
      rcases x with ⟨a, k, tw, i⟩
      rw [curryProg_query_inr_bind a k tw i cont, run_bind, run_query, pure_bind,
        ih (H' (a, k, tw) i)]
      rfl

private noncomputable def curryAdversary {γ α : Type} {S : ℕ}
    (A : AIROMAdversary (Domain Salt K Tweak L) (BitString m) S γ α) :
    AIROMAdversary (Salt × K × Tweak) (Sector L m) S γ α where
  preprocess H' := A.preprocess (curryOracleEquiv.symm H')
  online σ c := curryProg (A.online σ c)

private theorem isQueryBounded_curryAdversary {γ α : Type} {S T : ℕ}
    {A : AIROMAdversary (Domain Salt K Tweak L) (BitString m) S γ α}
    (hA : A.IsQueryBounded T) : (curryAdversary A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ c =>
    isQueryBounded_curryProg (hA.online_bounded σ c)

private theorem run_sectorRealLoop_eq_curried [DecidableEq Tweak] (sel : Req → Sector L m)
    (H' : Salt × K × Tweak → Sector L m) (a : Salt) (k : K)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      (sectorRealLoop querySectorM sel a k B r used st).run
          (fun x => pure (curryOracleEquiv.symm H' x)) =
        (sectorRealLoop (fun a' k' tw => ProbOracleComp.query (a', k', tw)) sel a k
          (fun c => curryProg (B c)) r used st).run (fun x => pure (H' x))
  | 0, _, st => by
    rw [sectorRealLoop, sectorRealLoop, run_bind, run_bind, run_curryProg]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, used, st => by
    rw [sectorRealLoop, sectorRealLoop, run_bind, run_bind, run_curryProg]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact run_sectorRealLoop_eq_curried sel H' a k B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_querySectorM, run_query, pure_bind]
        exact run_sectorRealLoop_eq_curried sel H' a k B r' (insert p.1 used) _

private theorem run_sectorRandLoop_eq_curried [DecidableEq Tweak]
    (H' : Salt × K × Tweak → Sector L m) (a : Salt)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      (sectorRandLoop a B r used st).run (fun x => pure (curryOracleEquiv.symm H' x)) =
        (sectorRandLoop a (fun c => curryProg (B c)) r used st).run (fun x => pure (H' x))
  | 0, _, st => by
    rw [sectorRandLoop, sectorRandLoop, run_bind, run_bind, run_curryProg]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, used, st => by
    rw [sectorRandLoop, sectorRandLoop, run_bind, run_bind, run_curryProg]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact run_sectorRandLoop_eq_curried H' a B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_sample]
        exact congrArg (_ >>= ·) (funext fun _ => run_sectorRandLoop_eq_curried H' a B r' _ _)

private theorem airom_sectorRealGame_eq_curried [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {S q : ℕ}
    (sel : Req → Sector L m)
    (A : AIROMAdversary (Domain Salt K Tweak L) (BitString m) S
      (StateReply Salt State L m) ((Tweak × Req × State) ⊕ Bool)) :
    airomGame (sectorRealExp querySectorM sel q) A =
      airomGame (sectorRealExp (fun a' k' tw => ProbOracleComp.query (a', k', tw)) sel q)
        (curryAdversary A) := by
  have hmap : (uniformOracle (Salt × K × Tweak) (Sector L m)).map curryOracleEquiv.symm =
      uniformOracle (Domain Salt K Tweak L) (BitString m) :=
    Probability.PMF.uniformOfFintype_map_equiv curryOracleEquiv.symm
  rw [airomGame, airomGame, ← hmap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H' => congrArg ProbComp.eval ?_)
  simp only [curryAdversary, sectorRealExp, run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a =>
    congrArg (_ >>= ·) (funext fun k =>
      run_sectorRealLoop_eq_curried sel H' a k
        (A.online (A.preprocess (curryOracleEquiv.symm H'))) q ∅ none))

private theorem airom_sectorRandGame_eq_curried [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {S q : ℕ}
    (A : Adversary Salt K Tweak State L m S) :
    randGame q A = airomGame (sectorRandExp q) (curryAdversary A) := by
  have hmap : (uniformOracle (Salt × K × Tweak) (Sector L m)).map curryOracleEquiv.symm =
      uniformOracle (Domain Salt K Tweak L) (BitString m) :=
    Probability.PMF.uniformOfFintype_map_equiv curryOracleEquiv.symm
  rw [randGame, airomGame, airomGame, ← hmap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H' => congrArg ProbComp.eval ?_)
  simp only [randExp, curryAdversary, sectorRandExp, run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a =>
    run_sectorRandLoop_eq_curried H' a
      (A.online (A.preprocess (curryOracleEquiv.symm H'))) q ∅ none)

end CurryBridge

/-! ### Public `BF-ROM` and `AI-ROM` Security Theorems -/

section MainBounds

variable {Salt K Tweak State : Type} {L m : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Tweak] [DecidableEq Tweak]

/-- **BF-ROM Salted Sector Encryption `IND$-CPA` Bound.** Valid for all `P, q, T, L`. -/
public theorem bfrom_realRand_le {P q T : ℕ}
    (O : BitFixingOracle (Domain Salt K Tweak L) (BitString m) P)
    (B : Online Salt K Tweak State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (realExp q) B) (bfromGame O (randExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) :=
  bfrom_sectorRealRand_le querySectorM (Equiv.curry Tweak (Fin L) (BitString m))
    (fun H a k tw => run_querySectorM H a k tw) O B hB

/-- **BF-ROM Salted Sector Encryption Left-vs-Right `IND-CPA` Bound.** Valid for all `P, q, T, L`.
-/
public theorem bfrom_lr_le {P q T : ℕ}
    (O : BitFixingOracle (Domain Salt K Tweak L) (BitString m) P)
    (B : LROnline Salt K Tweak State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (lrExp q false) B) (bfromGame O (lrExp q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  unfold lrExp
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact bfrom_sectorLR_le querySectorM (Equiv.curry Tweak (Fin L) (BitString m))
    (fun H a k tw => run_querySectorM H a k tw) O B hB

/-- **AI-ROM Salted Sector Encryption `IND$-CPA` Bound.** Independent of sector length `L`. -/
public theorem airom_realRand_le {S q T P : ℕ}
    (A : Adversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (realGame q A) (randGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  let qm : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × Tweak => Sector L m) (Sector L m) :=
    fun a k tw => ProbOracleComp.query (a, k, tw)
  rw [realGame]
  unfold realExp
  rw [airom_sectorRealGame_eq_curried id A, airom_sectorRandGame_eq_curried A]
  exact airom_to_bfrom_distinguish_exp_of_le (sectorRealExp qm id q) (sectorRandExp q)
    (fun _ hB => by
      simpa only [mul_one] using isQueryBounded_sectorRealExp qm
        (fun a k tw => IsQueryBounded.query (a, k, tw)) id hB)
    (fun _ hB => (isQueryBounded_sectorRandExp hB).mono (Nat.le_add_right _ _))
    (curryAdversary A) (isQueryBounded_curryAdversary hA) hP hslack
    fun O σ => bfrom_sectorRealRand_le qm (Equiv.refl _) (fun _ _ _ _ => run_query _ _) O
      ((curryAdversary A).online σ) ((isQueryBounded_curryAdversary hA).online_bounded σ)

/-- **AI-ROM Salted Sector Encryption Left-vs-Right `IND-CPA` Bound.** Independent of `L`. -/
public theorem airom_lr_le {S q T P : ℕ}
    (A : LRAdversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (lrGame q false A) (lrGame q true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  let qm : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × Tweak => Sector L m) (Sector L m) :=
    fun a k tw => ProbOracleComp.query (a, k, tw)
  rw [lrGame, lrGame]
  unfold lrExp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [airom_sectorRealGame_eq_curried Prod.fst A, airom_sectorRealGame_eq_curried Prod.snd A]
  exact airom_to_bfrom_distinguish_exp_of_le
    (sectorRealExp qm Prod.fst q) (sectorRealExp qm Prod.snd q)
    (fun _ hB => by
      simpa only [mul_one] using isQueryBounded_sectorRealExp qm
        (fun a k tw => IsQueryBounded.query (a, k, tw)) Prod.fst hB)
    (fun _ hB => by
      simpa only [mul_one] using isQueryBounded_sectorRealExp qm
        (fun a k tw => IsQueryBounded.query (a, k, tw)) Prod.snd hB)
    (curryAdversary A) (isQueryBounded_curryAdversary hA) hP hslack
    fun O σ => bfrom_sectorLR_le qm (Equiv.refl _) (fun _ _ _ _ => run_query _ _) O
      ((curryAdversary A).online σ) ((isQueryBounded_curryAdversary hA).online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` `IND$-CPA` Bound.** Valid for all `S, q, T, L`. -/
public theorem airom_realRand_le_sqrt {S q T : ℕ}
    (A : Adversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (realGame q A) (randGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (realGame q A) (randGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_realRand_le (q := q) (P := P) A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

/-- **Balanced Square-Root `AI-ROM` `LR IND-CPA` Bound.** Valid for all `S, q, T, L`. -/
public theorem airom_lr_le_sqrt {S q T : ℕ}
    (A : LRAdversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (lrGame q false A) (lrGame q true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + 2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (lrGame q false A) (lrGame q true A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ))
    (rest := 2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_lr_le (q := q) (P := P) A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

end MainBounds

/-! ### Asymptotic `AI-ROM` Security (Without `hSalt` or `PolynomiallyBounded L`) -/

section Asymptotic

variable {Salt K Tweak State : ℕ → Type} {L m S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]

/-- **Asymptotic `AI-ROM` Salted Sector Encryption `IND$-CPA` Security.** Requires neither
`hSalt` nor `PolynomiallyBounded L`. -/
public theorem negligible_airom_realRand
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, Adversary (Salt n) (K n) (Tweak n) (State n) (L n) (m n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (realGame (q n) (A n)) (randGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add hq
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (realGame (q n) (A n)) (randGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact (airom_asymp_step (c := 1) (extra := 0) (extraNum := 0)
      zero_le_one Fintype.card_pos hKn (by simp) fun P hP => by
        simpa only [one_mul, add_zero] using airom_realRand_le (q := q n) (P := P) (A n) hAn hP
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq (by
      simp only [poly1, poly2]
      push_cast
      ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted Sector Encryption Left-vs-Right `IND-CPA` Security.** Requires
neither `hSalt` nor `PolynomiallyBounded L`. -/
public theorem negligible_airom_lr
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, LRAdversary (Salt n) (K n) (Tweak n) (State n) (L n) (m n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (lrGame (q n) false (A n)) (lrGame (q n) true (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n
  let poly2 : ℕ → ℕ := fun n => 1 + 2 * ((q n + 1) * T n)
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add hq
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add
      ((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul hT))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (lrGame (q n) false (A n)) (lrGame (q n) true (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact (airom_asymp_step (c := 2) (extra := 0) (extraNum := 0)
      zero_le_two Fintype.card_pos hKn (by simp) fun P hP => by
        simpa only [mul_div_assoc, add_zero] using airom_lr_le (q := q n) (P := P) (A n) hAn hP
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq (by
      simp only [poly1, poly2]
      push_cast
      ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

private example {State : ℕ → Type}
    (A : ∀ n, Adversary (BitString n) (BitString n) (BitString n) (State n) (2 ^ n) 4 0)
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage (realGame 1 (A n)) (randGame 1 (A n))) :=
  negligible_airom_realRand (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, LRAdversary (BitString n) (BitString n) (BitString n) (State n) (2 ^ n) 4 0)
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage (lrGame 1 false (A n)) (lrGame 1 true (A n))) :=
  negligible_airom_lr (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) A (.of_forall hA)

end Asymptotic

end Cslib.Crypto.AIROM.SaltedSectorEnc
