/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Reversibility
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import Mathlib.Tactic.Ring

/-!
# Lange-McKenzie-Tapp (2000): Clean and Uncleaned Reversible Space Equalities

Formalizes the space-optimal clean, reverse-halting reversible simulation of
[LangeMcKenzieTapp2000] (Sections 2.1-2.2 and Section 3.2, Theorem 3.3 and Remarks) directly on the
library's canonical `Turing.MultiTapeTM` and `Cslib.Complexity.DSPACE` / `L` / `PSPACE` models:

* **Clean, reverse-halting reversible space classes** `Cslib.Complexity.CleanRevSPACE`,
  `Cslib.Complexity.CleanRevL`, and `Cslib.Complexity.CleanRevPSPACE`, requiring
  `Turing.MultiTapeTM.IsReversible`, zero live non-clamping predecessors of `tm.initCfg input`
  (so the unique reverse computation from every halting output configuration halts at `initCfg`),
  and garbage-free halting via `Turing.MultiTapeTM.ComputesFunTidilyInTimeAndSpace` (all work tapes
  blank, all work heads at `0`, and input head restored to its initial position):
  * `Cslib.Complexity.CleanRevSPACE_eq_DSPACE`: `CleanRevSPACE enc s = DSPACE enc s` for every
    `s : ℕ → ℕ` (no space-constructibility or `log₂ ≤ s` hypothesis is needed because the simulator
    uses reversible iterative deepening on the fence radius `S = 0, 1, 2, …` followed by exact
    step-by-step uncomputation back to the initial configuration).
  * `Cslib.Complexity.CleanRevL_eq_L`: `CleanRevL enc = L enc`.
  * `Cslib.Complexity.CleanRevPSPACE_eq_PSPACE`: `CleanRevPSPACE enc = PSPACE enc`.
* **Uncleaned (dirty-halting) reversible space classes** `Cslib.Complexity.RevSPACE`,
  `Cslib.Complexity.RevL`, and `Cslib.Complexity.RevPSPACE`, defined via
  `Cslib.Complexity.RevDecidableInTimeAndSpace`. These permit halting with arbitrary work-tape
  garbage and unreset head positions and do not enforce reverse-halting at `initCfg`.
  `RevSPACE_eq_DSPACE`, `RevL_eq_L`, and `RevPSPACE_eq_PSPACE` follow as corollaries of the clean,
  reverse-halting equalities via `CleanRevSPACE_subset_RevSPACE`.

## Main definitions

* `Cslib.Complexity.CleanRevSPACE`: clean, reverse-halting reversible deterministic space classes.
* `Cslib.Complexity.CleanRevL`: clean, reverse-halting reversible logarithmic space
  (`CleanRevSPACE Nat.log2`).
* `Cslib.Complexity.CleanRevPSPACE`: clean, reverse-halting reversible polynomial space
  (`⋃ k, CleanRevSPACE (· ^ k)`).
* `Cslib.Complexity.RevSPACE`: uncleaned (dirty-halting) reversible deterministic space classes.
* `Cslib.Complexity.RevL`: uncleaned reversible logarithmic space (`RevSPACE Nat.log2`).
* `Cslib.Complexity.RevPSPACE`: uncleaned reversible polynomial space (`⋃ k, RevSPACE (· ^ k)`).

## Main results

* `Cslib.Complexity.CleanRevSPACE_subset_RevSPACE`
* `Cslib.Complexity.CleanRevSPACE_eq_DSPACE`
* `Cslib.Complexity.CleanRevL_eq_L`
* `Cslib.Complexity.CleanRevPSPACE_eq_PSPACE`
* `Cslib.Complexity.RevSPACE_eq_DSPACE`
* `Cslib.Complexity.RevL_eq_L`
* `Cslib.Complexity.RevPSPACE_eq_PSPACE`

## Implementation notes

The internal reversible simulation is factored into seven cohesive submodules under
`CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp`:

1. `NormalForm`: `padOneTape`, the boundary-aware normal form `paddedBoundaryTM`, the weak
   boundary invariant `BdWeakQ` (forward and backward safety), `LmtStep`, and `inSteps`/`stepIdx`.
2. `Machine`: the `2 * (k + 1)`-work-tape fence layout (`fenceTape`), `ScanId`, `LmtState`, and
   the zero-error-state reversible transition function `lmtTr` / `lmtTM`.
3. `Reversibility`: unconditional global reversibility (`lmtTM_isReversible`) via local move-vector
   determinism, exact pre-image inversion, and the non-clamping invariant `LmtInv`.
4. `Fence`: lockstep configurations `lmtCfg`, space-bounded reachability `ReachesWithin`,
   generic Fredkin scan loops, reversible fence extension, and boot.
5. `CheckInit`: reversible `checkBlank` / `checkBlank⁻¹` and `checkInit` / `checkInit⁻¹`.
6. `EulerTour`: the finite fenced configuration forest `FencedCfg` and full reversible Euler-tour
   rounds (`lmt_euler_round`).
7. `Simulation`: trajectory lifting/truncation (`lmtBase_sim_M`, `fc_trunc_or_match`) and
   iterative deepening (`lmtTM_spec`, `lmtTM_spec_reaches_haltFinal`).

Because `lmtTM` halts leaving `fenceTape S₀` on its `k + 1` marker tapes and has an unreachable
transition from `.peekTest` targeting `.boot`, this umbrella module wraps `lmtTM` privately in a
compute-record-uncompute reversible machine `cleanLmtTM` on the same `2 * (k + 1)` work tapes that
runs `lmtTM` forward to `.haltFinal b`, records `b` in finite control, unwinds every step of
`lmtTM` back to `initCfg` (clearing all data and marker tapes and restoring every head), and emits
`[b]` from a zero-in-degree initial-state transition table. Downstream callers see only the
complexity-class definitions and headline equalities.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354-367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity.LangeMcKenzieTapp

/-- **Clean, reverse-halting reversible deterministic space (`CleanRevSPACE`)**
[LangeMcKenzieTapp2000, Sections 2.1-2.2]: languages decided cleanly (garbage-free, via
`Turing.MultiTapeTM.ComputesFunTidilyInTimeAndSpace`: halting with every work tape blank, every
work head at `0`, and the input head restored to its initial position) by a globally reversible
(`Turing.MultiTapeTM.IsReversible`) `MultiTapeTM` whose initial configurations have no live
non-clamping predecessor (so the unique reverse computation from every halting output configuration
halts at `initCfg`), within visited work-tape space `O(s n)` and some time bound depending only on
the input length `n`. -/
@[expose] def CleanRevSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ t : ℕ → ℕ,
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      tm.IsReversible ∧
      (∀ (input : List Bool) (c : Cfg k Bool State input),
        ¬c.Halted → tm.NoInputClamp c → tm.step c ≠ tm.initCfg input) ∧
      tm.ComputesFunTidilyInTimeAndSpace enc encBool (indicator A)
        (fun a => t (enc a).length) (fun a => c₁ * s (enc a).length + c₂)}

/-- **Clean, reverse-halting reversible deterministic logarithmic space (`CleanRevL`)**:
`CleanRevSPACE enc Nat.log2` [LangeMcKenzieTapp2000, Sections 2.1-2.2 and 3.2]. -/
@[expose] def CleanRevL {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  CleanRevSPACE enc Nat.log2

/-- **Clean, reverse-halting reversible deterministic polynomial space (`CleanRevPSPACE`)**: the
union of `CleanRevSPACE enc (· ^ k)` over `k : ℕ`
[LangeMcKenzieTapp2000, Sections 2.1-2.2 and 3.2]. -/
@[expose] def CleanRevPSPACE {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ k, A ∈ CleanRevSPACE enc (· ^ k)}

/-- **Uncleaned reversible deterministic space (`RevSPACE`)** [LangeMcKenzieTapp2000]: languages
decided by a halting `IsReversible` `MultiTapeTM` within visited work-tape space `O(s n)`, for some
time bound depending only on the input length `n`.

Because `RevDecidableInTimeAndSpace` does not enforce clean halting or reverse-halting, witness
machines in `RevSPACE` are permitted to leave arbitrary work-tape garbage and unreset head
positions on halting (and `IsReversible` alone does not rule out incoming transitions to `q₀`),
distinct from the clean, reverse-halting reversible space class `CleanRevSPACE`. -/
@[expose] def RevSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ t : ℕ → ℕ,
    RevDecidableInTimeAndSpace A enc (fun a => t (enc a).length)
      fun a => c₁ * s (enc a).length + c₂}

/-- **Uncleaned reversible deterministic logarithmic space (`RevL`)**: `RevSPACE enc Nat.log2`
[LangeMcKenzieTapp2000].

Witness machines in `RevL` are permitted to halt with work-tape garbage and unreset heads; use
`CleanRevL` for the clean, reverse-halting reversible logarithmic space class. -/
@[expose] def RevL {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  RevSPACE enc Nat.log2

/-- **Uncleaned reversible deterministic polynomial space (`RevPSPACE`)**: the union of
`RevSPACE enc (· ^ k)` over `k : ℕ` [LangeMcKenzieTapp2000].

Witness machines in `RevPSPACE` are permitted to halt with work-tape garbage and unreset heads; use
`CleanRevPSPACE` for the clean, reverse-halting reversible polynomial space class. -/
@[expose] def RevPSPACE {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ k, A ∈ RevSPACE enc (· ^ k)}

/-- Every language in `CleanRevSPACE enc s` lies in the uncleaned class `RevSPACE enc s`. -/
theorem CleanRevSPACE_subset_RevSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    CleanRevSPACE enc s ⊆ RevSPACE enc s :=
  fun _ ⟨c₁, c₂, t, k, State, hfin, tm, hrev, _, htidy⟩ =>
    ⟨c₁, c₂, t, k, State, hfin, tm, hrev, htidy.computesFunInTimeAndSpace⟩

private theorem RevSPACE_subset_DSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    RevSPACE enc s ⊆ DSPACE enc s :=
  fun _ ⟨c₁, c₂, t, h⟩ => ⟨c₁, c₂, t, h.decidableInTimeAndSpace⟩

section CleanUncompute

variable {k : ℕ} {State : Type} [Fintype State]

private def lmtMark0 (k : ℕ) : Fin ((k + 1) + (k + 1)) := Fin.natAdd (k + 1) 0

private def cleanScanBit {M : MultiTapeTM (k + 1) Bool State} :
    LmtState (k + 1) State M → Option Bool
  | .scanEnter (.invRetTrue i (some b)) => if i = Fin.last k then some b else none
  | _ => none

private theorem lmtTM_tr_boot_and_scanBit (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    (((lmtTM M emptyAns).tr q inp w).state = some .boot ↔
      ∃ fe, q = .peekTest fe ∧ fe ≠ decide (w (lmtMark0 k) = some false)) ∧
      ((lmtTM M emptyAns).tr q inp w).state.bind cleanScanBit = none := by
  refine ⟨⟨fun hst => ?_, ?_⟩, ?_⟩
  · have ho := lmtTM_output_none_of_isSome M emptyAns q inp w (hst ▸ rfl)
    have hpre := lmtTM_pre_eq M emptyAns q inp w
    rw [hst, ho] at hpre
    simp only [lmtTargetPre, Prod.mk.injEq] at hpre
    have hw0 := congrFun hpre.2 (Fin.natAdd (k + 1) 0)
    have hq := hpre.1.symm
    simp only [wMark, hw0] at hq
    refine ⟨!decide (w (lmtMark0 k) = some false), ?_, by simp⟩
    rw [lmtMark0]
    convert hq
  · rintro ⟨fe, rfl, hne⟩
    rw [lmtTM_tr]
    dsimp only [lmtTr, wMark]
    rcases eq_or_ne (w (lmtMark0 k)) (some false) with hw | hw <;>
      cases fe <;> simp_all [noopAct, lmtMark0]
  · cases hst : ((lmtTM M emptyAns).tr q inp w).state with
    | none => rfl
    | some q' =>
      cases q' with
      | scanEnter id =>
        cases id with
        | invRetTrue i f =>
          cases f with
          | none => rfl
          | some b =>
            by_cases hi : i = Fin.last k
            · subst hi
              have ho := lmtTM_output_none_of_isSome M emptyAns q inp w (hst ▸ rfl)
              have hpre := lmtTM_pre_eq M emptyAns q inp w
              have hnotlt : ¬(Fin.last k).val + 1 < k + 1 := by simp [Fin.val_last]
              rw [hst, ho] at hpre
              simp only [lmtTargetPre, hnotlt, ↓reduceDIte, Prod.mk.injEq] at hpre
              have hq : q = .peekBackL := hpre.1.symm
              rw [hq, lmtTM_tr] at hst
              simp [lmtTr, singleMoveAct] at hst
            · simp [cleanScanBit, hi]
        | _ => rfl
      | _ => rfl

private abbrev LmtNonHalt (k : ℕ) (State : Type) [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (b : Bool) :=
  { q : LmtState (k + 1) State M // q ≠ .haltFinal b }

private def lmtFwdPred (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    (inp : Option Bool)
    (x : Option (LmtNonHalt k State M b) × (Fin ((k + 1) + (k + 1)) → Option Bool)) : Prop :=
  ∃ (q : LmtNonHalt k State M b) (q' : LmtState (k + 1) State M),
    x.1 = some q ∧ ((lmtTM M emptyAns).tr q.val inp x.2).state = some q'

private noncomputable def lmtFwdMap (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    (inp : Option Bool)
    (x : { x : Option (LmtNonHalt k State M b) × (Fin ((k + 1) + (k + 1)) → Option Bool) //
      lmtFwdPred M emptyAns b inp x }) :
    LmtState (k + 1) State M × (Fin ((k + 1) + (k + 1)) → Option Bool) :=
  let q := Classical.choose x.property
  (Classical.choose (Classical.choose_spec x.property),
    fun i => (((lmtTM M emptyAns).tr q.val inp x.val.2).workTapes i).1.getD (x.val.2 i))

private theorem lmtFwdMap_injective (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    (inp : Option Bool) : Function.Injective (lmtFwdMap M emptyAns b inp) := by
  rintro ⟨⟨o₁, w₁⟩, hx₁⟩ ⟨⟨o₂, w₂⟩, hx₂⟩ h
  obtain ⟨ho₁, hs₁⟩ := Classical.choose_spec (Classical.choose_spec hx₁)
  obtain ⟨ho₂, hs₂⟩ := Classical.choose_spec (Classical.choose_spec hx₂)
  have hq' : Classical.choose (Classical.choose_spec hx₁) =
      Classical.choose (Classical.choose_spec hx₂) := congrArg Prod.fst h
  have h1 := lmtTM_pre_eq M emptyAns (Classical.choose hx₁).val inp w₁
  have h2 := lmtTM_pre_eq M emptyAns (Classical.choose hx₂).val inp w₂
  rw [hs₁, lmtTM_output_none_of_isSome M emptyAns _ _ _ (hs₁ ▸ rfl)] at h1
  rw [hs₂, lmtTM_output_none_of_isSome M emptyAns _ _ _ (hs₂ ▸ rfl)] at h2
  have heq : ((Classical.choose hx₁).val, w₁) = ((Classical.choose hx₂).val, w₂) := by
    rw [← h1, ← h2, hq']
    exact congrArg (lmtTargetPre M emptyAns _ none inp) (congrArg Prod.snd h)
  obtain ⟨hq, hw⟩ := Prod.mk.inj heq
  exact Subtype.ext (Prod.ext (ho₁.trans ((congrArg some (Subtype.ext hq)).trans ho₂.symm)) hw)

open scoped Classical in
private noncomputable def lmtFwdEquiv (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    (inp : Option Bool) :
    (Option (LmtNonHalt k State M b) × (Fin ((k + 1) + (k + 1)) → Option Bool)) ≃
      (LmtState (k + 1) State M × (Fin ((k + 1) + (k + 1)) → Option Bool)) :=
  let K := (k + 1) + (k + 1)
  letI : Fintype (LmtState (k + 1) State M) := Fintype.ofFinite _
  let Src := Option (LmtNonHalt k State M b) × (Fin K → Option Bool)
  let Dst := LmtState (k + 1) State M × (Fin K → Option Bool)
  let eIn := Equiv.ofInjective (lmtFwdMap M emptyAns b inp) (lmtFwdMap_injective M emptyAns b inp)
  letI : Fintype { y : Dst // y ∉ Set.range (lmtFwdMap M emptyAns b inp) } := Fintype.ofFinite _
  have hcardS : Fintype.card (Option (LmtNonHalt k State M b)) =
      Fintype.card (LmtState (k + 1) State M) := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card (LmtState (k + 1) State M) := Fintype.card_pos_iff.mpr ⟨.boot⟩
    omega
  have hcardOut : Fintype.card { x : Src // ¬lmtFwdPred M emptyAns b inp x } =
      Fintype.card { y : Dst // y ∉ Set.range (lmtFwdMap M emptyAns b inp) } := by
    have h1 := Fintype.card_subtype_compl (lmtFwdPred M emptyAns b inp)
    have h2 :=
      Fintype.card_subtype_compl (fun y : Dst => y ∈ Set.range (lmtFwdMap M emptyAns b inp))
    have h3 : Fintype.card { x : Src // lmtFwdPred M emptyAns b inp x } =
        Fintype.card { y : Dst // y ∈ Set.range (lmtFwdMap M emptyAns b inp) } :=
      Fintype.card_congr eIn
    have hSD : Fintype.card Src = Fintype.card Dst := by
      simp only [Src, Dst, Fintype.card_prod, hcardS]
    change Fintype.card { x : Src // ¬lmtFwdPred M emptyAns b inp x } =
      Fintype.card { y : Dst // ¬(y ∈ Set.range (lmtFwdMap M emptyAns b inp)) }
    have h1' : Fintype.card { x : Src // ¬lmtFwdPred M emptyAns b inp x } =
        Fintype.card Src - Fintype.card { x : Src // lmtFwdPred M emptyAns b inp x } := h1
    omega
  (Equiv.sumCompl (lmtFwdPred M emptyAns b inp)).symm.trans
    ((Equiv.sumCongr eIn (Fintype.equivOfCardEq hcardOut)).trans
      (Equiv.sumCompl (fun y : Dst => y ∈ Set.range (lmtFwdMap M emptyAns b inp))))

private noncomputable def lmtBwdEquiv (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    (inp : Option Bool) :
    (LmtState (k + 1) State M × (Fin ((k + 1) + (k + 1)) → Option Bool)) ≃
      (Option (LmtNonHalt k State M b) × (Fin ((k + 1) + (k + 1)) → Option Bool)) :=
  (lmtFwdEquiv M emptyAns b inp).symm

private theorem lmtBwdEquiv_apply_of_step (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    {q q' : LmtState (k + 1) State M} {inp : Option Bool}
    {w : Fin ((k + 1) + (k + 1)) → Option Bool}
    (hst : ((lmtTM M emptyAns).tr q inp w).state = some q') (hq : q ≠ .haltFinal b) :
    lmtBwdEquiv M emptyAns b inp
        (q', fun i => (((lmtTM M emptyAns).tr q inp w).workTapes i).1.getD (w i)) =
      (some ⟨q, hq⟩, w) := by
  classical
  have hx : lmtFwdPred M emptyAns b inp (some ⟨q, hq⟩, w) := ⟨⟨q, hq⟩, q', rfl, hst⟩
  have hfwd : lmtFwdEquiv M emptyAns b inp (some ⟨q, hq⟩, w) =
      (q', fun i => (((lmtTM M emptyAns).tr q inp w).workTapes i).1.getD (w i)) := by
    unfold lmtFwdEquiv
    simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, Equiv.ofInjective_apply, lmtFwdMap]
    obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec hx)
    have hqeq : Classical.choose hx = ⟨q, hq⟩ := (Option.some.inj h1).symm
    generalize Classical.choose (Classical.choose_spec hx) = q0 at h2 ⊢
    rw [hqeq] at h2 ⊢
    exact Prod.ext (Option.some.inj (h2.symm.trans hst)) rfl
  exact hfwd ▸ (lmtFwdEquiv M emptyAns b inp).symm_apply_apply _

private inductive CleanLmtState (k : ℕ) (State : Type) [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) where
  | fwd (q : LmtState (k + 1) State M)
  | bwdMove (b : Bool) (q : LmtState (k + 1) State M)
  | bwdWrite (b : Bool) (q : LmtState (k + 1) State M)

private instance (M : MultiTapeTM (k + 1) Bool State) : Finite (CleanLmtState k State M) := by
  let _ : Fintype (LmtState (k + 1) State M) := Fintype.ofFinite _
  let enc : CleanLmtState k State M →
      LmtState (k + 1) State M ⊕ (Bool × LmtState (k + 1) State M) ⊕
        (Bool × LmtState (k + 1) State M)
    | .fwd q => .inl q
    | .bwdMove b q => .inr (.inl (b, q))
    | .bwdWrite b q => .inr (.inr (b, q))
  exact Finite.of_injective enc fun x y h => by cases x <;> cases y <;> simp_all [enc]

private def cleanPeekElse {k : ℕ} {Q : Type*} (x : Option Bool) :
    Action ((k + 1) + (k + 1)) Bool Q :=
  { inputTape := 0
    workTapes := fun j =>
      (if j = lmtMark0 k then
        match x with
        | none => some (some true)
        | some true => some (some false)
        | some false => none
      else none, 0)
    output := some (x == some true)
    state := none }

open scoped Classical in
private noncomputable def cleanLmtTr (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (st : CleanLmtState k State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    Action ((k + 1) + (k + 1)) Bool (CleanLmtState k State M) :=
  match st with
  | .fwd q =>
    if hH : ∃ b, q = .haltFinal b then
      noopAct (some (.bwdMove (Classical.choose hH) q))
    else if ∃ fe, q = .peekTest fe ∧ fe ≠ decide (w (lmtMark0 k) = some false) then
      cleanPeekElse (w (lmtMark0 k))
    else
      let act := lmtTr M emptyAns q inp w
      { act with output := none, state := act.state.map .fwd }
  | .bwdMove b q =>
    if q = .boot ∧ w (lmtMark0 k) = none then
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some b, state := none }
    else
      let mv := lmtTargetMoves M (some q)
      { inputTape := -mv.1
        workTapes := fun i => (none, -mv.2 i)
        output := none
        state := some (.bwdWrite b q) }
  | .bwdWrite b q' =>
    let res := lmtBwdEquiv M emptyAns b inp (q', w)
    { inputTape := 0
      workTapes := fun i => (some (res.2 i), 0)
      output := none
      state := some (match res.1 with
        | some q => .bwdMove b q.val
        | none => .fwd (.scanEnter (.invRetTrue (Fin.last k) (some b)))) }

private noncomputable def cleanLmtTM (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    MultiTapeTM ((k + 1) + (k + 1)) Bool (CleanLmtState k State M) :=
  ofTr (.fwd .boot) (cleanLmtTr M emptyAns)

private theorem cleanLmtTr_haltFinal (M : MultiTapeTM (k + 1) Bool State) (emptyAns b : Bool)
    (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    (cleanLmtTM M emptyAns).tr (.fwd (.haltFinal b)) inp w =
      noopAct (some (.bwdMove b (.haltFinal b))) := by
  have hex : ∃ b', (LmtState.haltFinal b : LmtState (k + 1) State M) = .haltFinal b' := ⟨b, rfl⟩
  have hch : Classical.choose hex = b := (LmtState.haltFinal.inj (Classical.choose_spec hex)).symm
  simp only [cleanLmtTM, tr_ofTr, cleanLmtTr, hex, ↓reduceDIte, hch]

private theorem cleanLmtTr_peekElse (M : MultiTapeTM (k + 1) Bool State) (emptyAns fe : Bool)
    (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool)
    (hne : fe ≠ decide (w (lmtMark0 k) = some false)) :
    (cleanLmtTM M emptyAns).tr (.fwd (.peekTest fe)) inp w = cleanPeekElse (w (lmtMark0 k)) := by
  have hnoH : ¬∃ b, (LmtState.peekTest fe : LmtState (k + 1) State M) = .haltFinal b := by simp
  have hP : ∃ fe', (LmtState.peekTest fe : LmtState (k + 1) State M) = .peekTest fe' ∧
      fe' ≠ decide (w (lmtMark0 k) = some false) := ⟨fe, rfl, hne⟩
  simp only [cleanLmtTM, tr_ofTr, cleanLmtTr, hnoH, ↓reduceDIte, hP, ↓reduceIte]

private theorem apply_noop_out {K : ℕ} {Q : Type*} {input : List Bool}
    {c : Cfg K Bool Q input} {st' : Option Q} {out : Option Bool} :
    ({ inputTape := 0, workTapes := fun _ => (none, 0), output := out, state := st' } :
        Action K Bool Q).apply c =
      ⟨st', c.inputPos, c.workTapes, c.workTapePos, c.output ++ out.toList⟩ :=
  Cfg.ext rfl (by simp [Action.apply_inputPos])
    (funext fun i => funext fun z => by simp [Action.apply_workTapes_eq_ite])
    (funext fun i => by simp [Action.apply_workTapePos])
    (by simp [Action.apply_output])

private theorem noInputClamp_of_halted {K : ℕ} {Q : Type*} {input : List Bool}
    {tm : MultiTapeTM K Bool Q} {c : Cfg K Bool Q input} (h : c.Halted) :
    tm.NoInputClamp c := by
  rw [NoInputClamp, h]
  trivial

private def withCleanSt {M : MultiTapeTM (k + 1) Bool State} {input : List Bool}
    (st : Option (CleanLmtState k State M))
    (c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) (out : List Bool) :
    Cfg ((k + 1) + (k + 1)) Bool (CleanLmtState k State M) input :=
  ⟨st, c.inputPos, c.workTapes, c.workTapePos, out⟩

private def isLmtStop {M : MultiTapeTM (k + 1) Bool State} {input : List Bool}
    (c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  (∃ b, c.state = some (.haltFinal b)) ∨
    ∃ fe, c.state = some (.peekTest fe) ∧ fe ≠ decide (c.workTapeSymbols (lmtMark0 k) = some false)

private theorem cleanLmtTM_fwd_run (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (input : List Bool) (n : ℕ)
    (hno : ∀ j < n, ¬isLmtStop ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j)) :
    let r := (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input)
    let C := cleanLmtTM M emptyAns
    C.runFrom (C.initCfg input) n = withCleanSt ((r n).state.map .fwd) (r n) [] ∧
      ∀ j < n, ¬(r j).Halted ∧ C.NoInputClamp (C.runFrom (C.initCfg input) j) ∧
        (r (j + 1)).state ≠ some .boot := by
  intro r C
  induction n with
  | zero => exact ⟨rfl, fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨hm_eq, hm_prev⟩ := ih fun j hj => hno j (Nat.lt_succ_of_lt hj)
    have hlive : ¬(r m).Halted := by
      cases m with
      | zero => simp [r, Cfg.Halted, runFrom, MultiTapeNTM.initCfg, Cfg.init, lmtTM]
      | succ m' =>
        intro hH
        obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp (hm_prev m' (Nat.lt_succ_self m')).1
        have hst : ((lmtTM M emptyAns).tr q' (r m').inputSymbol (r m').workTapeSymbols).state =
            none := by
          have hstep : r (m' + 1) = (lmtTM M emptyAns).step (r m') := runFrom_succ _ m'
          rw [Cfg.Halted, hstep, step_of_state hq'] at hH
          exact hH
        obtain ⟨b, rfl⟩ := (lmtTM_halt_iff M emptyAns q' _ _).1.mp hst
        exact hno m' (Nat.lt_succ_of_lt (Nat.lt_succ_self m')) (Or.inl ⟨b, hq'⟩)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
    have hnoH : ¬∃ b, q = .haltFinal b := fun ⟨b, hb⟩ =>
      hno m (Nat.lt_succ_self m) (Or.inl ⟨b, hq.trans (congrArg some hb)⟩)
    have hnoP : ¬∃ fe, q = .peekTest fe ∧
        fe ≠ decide ((r m).workTapeSymbols (lmtMark0 k) = some false) :=
      fun ⟨fe, hfe, hne⟩ =>
        hno m (Nat.lt_succ_self m) (Or.inr ⟨fe, hq.trans (congrArg some hfe), hne⟩)
    have htr : C.tr (.fwd q) (r m).inputSymbol (r m).workTapeSymbols =
        { (lmtTM M emptyAns).tr q (r m).inputSymbol (r m).workTapeSymbols with
          output := none
          state := ((lmtTM M emptyAns).tr q (r m).inputSymbol (r m).workTapeSymbols).state.map
            .fwd } := by
      simp only [C, cleanLmtTM, tr_ofTr, cleanLmtTr, hnoH, ↓reduceDIte, hnoP, ↓reduceIte, lmtTM_tr]
    have hstep_eq : C.runFrom (C.initCfg input) (m + 1) =
        withCleanSt ((r (m + 1)).state.map .fwd) (r (m + 1)) [] := by
      rw [runFrom_succ, hm_eq, hq, Option.map_some, step_of_state (q := .fwd q) rfl]
      change (C.tr (.fwd q) (r m).inputSymbol (r m).workTapeSymbols).apply _ = _
      rw [htr]
      have hrm : r (m + 1) = (lmtTM M emptyAns).step (r m) := runFrom_succ _ m
      rw [hrm, step_of_state hq]
      rfl
    have hnc_m : C.NoInputClamp (C.runFrom (C.initCfg input) m) := by
      rw [hm_eq, hq, Option.map_some]
      have hncL : (lmtTM M emptyAns).NoInputClamp (r m) := (lmtTM_isReversible M emptyAns).1 input m
      simp only [NoInputClamp, hq] at hncL
      change ((r m).inputPos.val = 0 → (C.tr (.fwd q) (r m).inputSymbol
          (r m).workTapeSymbols).inputTape ≠ .neg) ∧
        ((r m).inputPos.val = input.length + 1 → (C.tr (.fwd q) (r m).inputSymbol
          (r m).workTapeSymbols).inputTape ≠ .pos)
      rw [htr]
      exact hncL
    have hneBoot : (r (m + 1)).state ≠ some .boot := by
      have hrm : r (m + 1) = (lmtTM M emptyAns).step (r m) := runFrom_succ _ m
      rw [hrm, step_of_state hq]
      exact fun hb => hnoP ((lmtTM_tr_boot_and_scanBit M emptyAns q _ _).1.mp hb)
    refine ⟨hstep_eq, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hm_prev j hlt
    · exact ⟨hlive, hnc_m, hneBoot⟩

private theorem cleanLmtTM_bwd_step (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (input : List Bool) {b : Bool} {qm : LmtState (k + 1) State M} (j : ℕ)
    (hnotH : ¬((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).Halted)
    (hnext : ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) (j + 1)).state =
      some qm)
    (hqm_ne : qm ≠ .boot) :
    let r := (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input)
    let C := cleanLmtTM M emptyAns
    let c0 := withCleanSt (some (.bwdMove b qm)) (r (j + 1)) []
    ∃ qp, (r j).state = some qp ∧
      C.NoInputClamp c0 ∧ C.NoInputClamp (C.step c0) ∧
      (C.step c0).workTapePos = (r j).workTapePos ∧
      C.step (C.step c0) = withCleanSt (some (.bwdMove b qp)) (r j) [] := by
  intro r C c0
  obtain ⟨qp, hqp⟩ : ∃ qp, (r j).state = some qp := Option.ne_none_iff_exists'.mp hnotH
  have hstep : (lmtTM M emptyAns).step (r j) = r (j + 1) := (runFrom_succ _ j).symm
  have hact_st : ((lmtTM M emptyAns).tr qp (r j).inputSymbol (r j).workTapeSymbols).state =
      some qm := by
    change (r (j + 1)).state = some qm at hnext
    rw [← hstep, step_of_state hqp] at hnext
    exact hnext
  have hmv := lmtTM_moves_eq M emptyAns qp (r j).inputSymbol (r j).workTapeSymbols
  rw [hact_st] at hmv
  have hin : ((lmtTM M emptyAns).tr qp (r j).inputSymbol (r j).workTapeSymbols).inputTape =
      (lmtTargetMoves M (some qm)).1 := congrArg Prod.fst hmv
  have hwk : ∀ i, (((lmtTM M emptyAns).tr qp (r j).inputSymbol (r j).workTapeSymbols).workTapes i).2
      = (lmtTargetMoves M (some qm)).2 i := fun i => congrFun (congrArg Prod.snd hmv) i
  have hncL : (lmtTM M emptyAns).NoInputClamp (r j) := (lmtTM_isReversible M emptyAns).1 input j
  simp only [NoInputClamp, hqp, hin] at hncL
  let cMid : Cfg ((k + 1) + (k + 1)) Bool (CleanLmtState k State M) input :=
    ⟨some (.bwdWrite b qm), (r j).inputPos, (r (j + 1)).workTapes, (r j).workTapePos, []⟩
  have hmid : C.step c0 = cMid := by
    rw [step_of_state (q := .bwdMove b qm) rfl]
    simp only [C, cleanLmtTM, tr_ofTr, cleanLmtTr, hqm_ne, false_and, ↓reduceIte]
    refine Cfg.ext rfl (by
      simp only [Action.apply_inputPos, c0, cMid, withCleanSt, ← hstep, step_of_state hqp, hin]
      exact moveInputPos_neg_moveInputPos hncL)
      (funext fun i => funext fun z => by
        simp [Action.apply_workTapes_eq_ite, c0, cMid, withCleanSt])
      (funext fun i => by
        simp only [Action.apply_workTapePos, c0, cMid, withCleanSt, ← hstep, step_of_state hqp,
          hwk i]
        cases (lmtTargetMoves M (some qm)).2 i <;> simp) rfl
  have hnc0 : C.NoInputClamp c0 := by
    simp only [NoInputClamp, c0, withCleanSt, C, cleanLmtTM, tr_ofTr, cleanLmtTr, hqm_ne,
      false_and, ↓reduceIte, ← hstep, step_of_state hqp, Action.apply_inputPos, hin]
    exact noInputClamp_rev_move (r j).inputPos (lmtTargetMoves M (some qm)).1
  have hqp_ne : qp ≠ .haltFinal b := fun h =>
    Option.some_ne_none _ (hact_st.symm.trans ((lmtTM_halt_iff M emptyAns qp _ _).1.mpr ⟨b, h⟩))
  have hpostW : cMid.workTapeSymbols = fun i =>
      (((lmtTM M emptyAns).tr qp (r j).inputSymbol (r j).workTapeSymbols).workTapes i).1.getD
        ((r j).workTapeSymbols i) := funext fun i => by
    simp [cMid, Cfg.workTapeSymbols, ← hstep, step_of_state hqp, Action.apply_workTapes_eq_ite]
  refine ⟨qp, hqp, hnc0,
    hmid ▸ noInputClamp_of_zero_move rfl (by simp [C, cleanLmtTM, tr_ofTr, cleanLmtTr]),
    congrArg Cfg.workTapePos hmid, ?_⟩
  rw [hmid, step_of_state (q := .bwdWrite b qm) rfl]
  change (C.tr (.bwdWrite b qm) (r j).inputSymbol cMid.workTapeSymbols).apply cMid = _
  rw [hpostW]
  simp only [C, cleanLmtTM, tr_ofTr, cleanLmtTr,
    lmtBwdEquiv_apply_of_step M emptyAns b hact_st hqp_ne]
  refine Cfg.ext rfl (by simp [Action.apply_inputPos, cMid, withCleanSt])
    (funext fun i => funext fun z => by
      rw [Action.apply_workTapes_eq_ite]
      split_ifs with hz
      · subst hz
        simp [cMid, withCleanSt, Cfg.workTapeSymbols]
      · simp [cMid, withCleanSt, ← hstep, step_of_state hqp, Action.apply_workTapes_eq_ite, hz])
    (funext fun i => by simp [Action.apply_workTapePos, cMid, withCleanSt]) rfl

private theorem cleanLmtTM_bwd_run (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (input : List Bool) {T : ℕ} {b : Bool}
    (hT_st : ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) T).state =
      some (.haltFinal b))
    (hT_eq : (cleanLmtTM M emptyAns).runFrom ((cleanLmtTM M emptyAns).initCfg input) T =
      withCleanSt (some (.fwd (.haltFinal b)))
        ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) T) [])
    (hprev : ∀ j < T,
      ¬((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).Halted ∧
      ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) (j + 1)).state ≠ some .boot) :
    let r := (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input)
    let C := cleanLmtTM M emptyAns
    C.runFrom (C.initCfg input) (3 * T + 2) = wordsCfg input none (fun _ => []) [b] ∧
      ∀ t ≥ T, C.NoInputClamp (C.runFrom (C.initCfg input) t) ∧
        (t ≤ 3 * T + 2 → ∃ j ≤ T, (C.runFrom (C.initCfg input) t).workTapePos =
          (r j).workTapePos) := by
  intro r C
  have hturn : C.runFrom (C.initCfg input) (T + 1) =
      withCleanSt (some (.bwdMove b (.haltFinal b))) (r T) [] := by
    rw [runFrom_succ, hT_eq, step_of_state (q := .fwd (.haltFinal b)) rfl,
      show C.tr (.fwd (.haltFinal b)) _ _ = noopAct _ from cleanLmtTr_haltFinal M emptyAns b _ _]
    exact apply_noop_out
  have hloop : ∀ m ≤ T, ∃ q, (r (T - m)).state = some q ∧
      C.runFrom (C.initCfg input) (T + 1 + 2 * m) =
        withCleanSt (some (.bwdMove b q)) (r (T - m)) [] := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨.haltFinal b, hT_st, hturn⟩
    | succ m ih =>
      intro hm
      obtain ⟨qm, hqm, hcm⟩ := ih (by omega)
      have hsucc : T - (m + 1) + 1 = T - m := by omega
      obtain ⟨qp, hqp, _, _, _, hstep2⟩ := cleanLmtTM_bwd_step M emptyAns input (b := b)
        (T - (m + 1)) (hprev _ (by omega)).1 (hsucc.symm ▸ hqm)
        fun hb => (hprev (T - (m + 1)) (by omega)).2 (by rw [hsucc, hqm, hb])
      exact ⟨qp, hqp, by
        rw [show T + 1 + 2 * (m + 1) = (T + 1 + 2 * m + 1) + 1 by omega,
          runFrom_succ, runFrom_succ, hcm, ← hsucc]
        exact hstep2⟩
  have hcT : C.runFrom (C.initCfg input) (T + 1 + 2 * T) =
      withCleanSt (some (.bwdMove b .boot)) ((lmtTM M emptyAns).initCfg input) [] := by
    obtain ⟨qT, hqT, hcT⟩ := hloop T le_rfl
    rw [Nat.sub_self] at hqT hcT
    obtain rfl : qT = .boot := Option.some.inj hqT.symm
    exact hcT
  have hm0 : (withCleanSt (some (.bwdMove b .boot))
      ((lmtTM M emptyAns).initCfg input) []).workTapeSymbols (lmtMark0 k) = none := rfl
  have hhalt : C.runFrom (C.initCfg input) (3 * T + 2) = wordsCfg input none (fun _ => []) [b] := by
    rw [show 3 * T + 2 = (T + 1 + 2 * T) + 1 by omega, runFrom_succ, hcT,
      step_of_state (q := .bwdMove b .boot) rfl]
    simp only [C, cleanLmtTM, tr_ofTr, cleanLmtTr, hm0, and_self, ↓reduceIte, apply_noop_out]
    exact Cfg.ext rfl rfl (funext fun i => funext fun z => by
      simp [wordsCfg, withCleanSt, MultiTapeNTM.initCfg, Cfg.init]) rfl rfl
  refine ⟨hhalt, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact ⟨hT_eq ▸ noInputClamp_of_zero_move rfl (by simp [C, cleanLmtTr_haltFinal, noopAct]),
      fun _ => ⟨T, le_rfl, congrArg Cfg.workTapePos hT_eq⟩⟩
  · rcases lt_or_ge t (T + 1 + 2 * T) with hlt | hge
    · set m := (t - (T + 1)) / 2
      have hsucc : T - (m + 1) + 1 = T - m := by omega
      obtain ⟨qm, hqm, hcm⟩ := hloop m (by omega)
      obtain ⟨_, _, hnc0, hnc1, hpos1, _⟩ := cleanLmtTM_bwd_step M emptyAns input (b := b)
        (T - (m + 1)) (hprev _ (by omega)).1 (hsucc.symm ▸ hqm)
        fun hb => (hprev (T - (m + 1)) (by omega)).2 (by rw [hsucc, hqm, hb])
      rcases Nat.mod_two_eq_zero_or_one (t - (T + 1)) with hmod | hmod
      · rw [show t = T + 1 + 2 * m by omega, hcm]
        exact ⟨hsucc ▸ hnc0, fun _ => ⟨T - m, by omega, rfl⟩⟩
      · rw [show t = (T + 1 + 2 * m) + 1 by omega, runFrom_succ, hcm, ← hsucc]
        exact ⟨hnc1, fun _ => ⟨T - (m + 1), by omega, hpos1⟩⟩
    · rcases eq_or_lt_of_le hge with rfl | hgt2
      · exact ⟨hcT ▸ noInputClamp_of_zero_move rfl (by
          simp only [C, cleanLmtTM, tr_ofTr, cleanLmtTr, hm0, and_self, ↓reduceIte]),
          fun _ => ⟨0, Nat.zero_le T, congrArg Cfg.workTapePos hcT⟩⟩
      · have hrun := (runFrom_eq_of_halt C _ (by omega : 3 * T + 2 ≤ t) (hhalt ▸ rfl)).trans hhalt
        exact ⟨noInputClamp_of_halted (congrArg Cfg.state hrun),
          fun _ => ⟨0, Nat.zero_le T, congrArg Cfg.workTapePos hrun⟩⟩

open scoped Classical in
private theorem cleanLmtTM_noInputClamp (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (input : List Bool) (t : ℕ) :
    (cleanLmtTM M emptyAns).NoInputClamp
      ((cleanLmtTM M emptyAns).runFrom ((cleanLmtTM M emptyAns).initCfg input) t) := by
  if hex : ∃ j, isLmtStop ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j) then
    set T := Nat.find hex
    obtain ⟨hT_eq, hprev⟩ := cleanLmtTM_fwd_run M emptyAns input T fun j hj => Nat.find_min hex hj
    if ht : t < T then exact (hprev t ht).2.1 else
    rcases Nat.find_spec hex with ⟨b, hT_st⟩ | ⟨fe, hT_st, hne⟩
    · exact ((cleanLmtTM_bwd_run M emptyAns input hT_st
        (by simpa only [T, hT_st, Option.map_some] using hT_eq)
        fun j hj => ⟨(hprev j hj).1, (hprev j hj).2.2⟩).2 t (by omega)).1
    · rw [hT_st, Option.map_some] at hT_eq
      have htr (inp) := cleanLmtTr_peekElse M emptyAns fe inp _ hne
      rcases eq_or_lt_of_le (Nat.not_lt.mp ht) with rfl | hgt
      · exact hT_eq ▸ noInputClamp_of_zero_move rfl ((htr _).symm ▸ rfl)
      · have hh : ((cleanLmtTM M emptyAns).runFrom
            ((cleanLmtTM M emptyAns).initCfg input) (T + 1)).Halted := by
          rw [runFrom_succ, hT_eq, step_of_state (q := .fwd (.peekTest fe)) rfl]
          exact congrArg Action.state (htr _)
        exact noInputClamp_of_halted ((congrArg Cfg.state (runFrom_eq_of_halt _ _ hgt hh)).trans hh)
  else exact ((cleanLmtTM_fwd_run M emptyAns input (t + 1)
    fun j _ h => hex ⟨j, h⟩).2 t (Nat.lt_succ_self t)).2.1

open scoped Classical in
private noncomputable def cleanTargetMoves (M : MultiTapeTM (k + 1) Bool State) :
    Option (CleanLmtState k State M) → SignType × (Fin ((k + 1) + (k + 1)) → SignType)
  | none | some (.bwdMove _ _) => (0, fun _ => 0)
  | some (.fwd q') =>
    if (cleanScanBit q').isSome then (0, fun _ => 0) else lmtTargetMoves M (some q')
  | some (.bwdWrite _ q) =>
    let mv := lmtTargetMoves M (some q)
    (-mv.1, fun i => -mv.2 i)

open scoped Classical in
private noncomputable def cleanTargetPre (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (st' : Option (CleanLmtState k State M)) (out inp : Option Bool)
    (postW : Fin ((k + 1) + (k + 1)) → Option Bool) :
    CleanLmtState k State M × (Fin ((k + 1) + (k + 1)) → Option Bool) :=
  match st' with
  | none =>
    match postW (lmtMark0 k), out with
    | none, _ => (.bwdMove (out.getD false) .boot, postW)
    | some false, some false => (.fwd (.peekTest false), postW)
    | some true, some false => (.fwd (.peekTest true), Function.update postW (lmtMark0 k) none)
    | some false, some true =>
      (.fwd (.peekTest true), Function.update postW (lmtMark0 k) (some true))
    | _, _ => (.fwd .boot, postW)
  | some (.fwd q') =>
    match cleanScanBit q' with
    | some b =>
      let res := (lmtBwdEquiv M emptyAns b inp).symm (none, postW)
      (.bwdWrite b res.1, res.2)
    | none =>
      let pre := lmtTargetPre M emptyAns (some q') none inp postW
      (.fwd pre.1, pre.2)
  | some (.bwdMove b q) =>
    if hq : q = .haltFinal b then (.fwd (.haltFinal b), postW)
    else
      let res := (lmtBwdEquiv M emptyAns b inp).symm (some ⟨q, hq⟩, postW)
      (.bwdWrite b res.1, res.2)
  | some (.bwdWrite b q) => (.bwdMove b q, postW)

private theorem cleanLmtTM_isReversible_and_ne_boot (M : MultiTapeTM (k + 1) Bool State)
    (emptyAns : Bool) :
    (cleanLmtTM M emptyAns).IsReversible ∧
      ∀ q inp w, ((cleanLmtTM M emptyAns).tr q inp w).state ≠ some (.fwd .boot) := by
  have hall : ∀ q inp w, let a := (cleanLmtTM M emptyAns).tr q inp w
      (a.state = none ↔ a.output.isSome = true) ∧ a.state ≠ some (.fwd .boot) ∧
      (a.inputTape, fun i => (a.workTapes i).2) = cleanTargetMoves M a.state ∧
      cleanTargetPre M emptyAns a.state a.output inp
        (fun i => (a.workTapes i).1.getD (w i)) = (q, w) := fun q inp w => by
    cases q with
    | fwd q₀ =>
      by_cases hH : ∃ b, q₀ = .haltFinal b
      · exact hH.elim fun b hb =>
          hb ▸ by simp [cleanLmtTr_haltFinal, noopAct, cleanTargetMoves, cleanTargetPre]
      · by_cases hP : ∃ fe, q₀ = .peekTest fe ∧ fe ≠ decide (w (lmtMark0 k) = some false)
        · obtain ⟨fe, rfl, hne⟩ := hP
          rw [cleanLmtTr_peekElse M emptyAns fe inp w hne]
          rcases hw0 : w (lmtMark0 k) with _ | _ | _ <;> cases fe <;> rw [hw0] at hne
          all_goals first | exact absurd rfl hne | exact ⟨by simp [cleanPeekElse],
            by simp [cleanPeekElse], by simp [cleanPeekElse, cleanTargetMoves],
            Prod.ext (by simp [cleanPeekElse, cleanTargetPre, hw0]) (funext fun i => by
              by_cases hi : i = lmtMark0 k <;> simp_all [cleanPeekElse, cleanTargetPre])⟩
        · have hp := lmtTM_tr_boot_and_scanBit M emptyAns q₀ inp w
          obtain ⟨q', hst⟩ := Option.ne_none_iff_exists'.mp
            fun h => hH ((lmtTM_halt_iff M emptyAns q₀ inp w).1.mp h)
          have ho := lmtTM_output_none_of_isSome M emptyAns q₀ inp w (hst ▸ rfl)
          have hpre := lmtTM_pre_eq M emptyAns q₀ inp w
          rw [hst, ho] at hpre
          simpa [cleanLmtTM, cleanLmtTr, hH, hP, ← lmtTM_tr, hst, cleanTargetMoves, cleanTargetPre,
            hpre, show q' ≠ .boot from fun hb => hP (hp.1.mp (hb ▸ hst)),
            show cleanScanBit q' = none by simpa only [hst, Option.bind_some] using hp.2]
            using lmtTM_moves_eq M emptyAns q₀ inp w
    | bwdMove b q₀ => by_cases hq : q₀ = .boot ∧ w (lmtMark0 k) = none <;>
        simp [cleanLmtTM, cleanLmtTr, hq, cleanTargetMoves, cleanTargetPre]
    | bwdWrite b q' =>
      simp only [cleanLmtTM, tr_ofTr, cleanLmtTr]
      rcases hres : lmtBwdEquiv M emptyAns b inp (q', w) with ⟨_ | qh, w'⟩
      · simp [cleanTargetMoves, cleanTargetPre, cleanScanBit, ← hres]
      · simp [cleanTargetMoves, cleanTargetPre, ← hres, qh.property]
  exact ⟨IsReversible.of_local_witness (cleanLmtTM_noInputClamp M emptyAns)
    (fun _ _ _ _ _ _ hst => by simp [Bool.eq_iff_iff, ← (hall _ _ _).1, hst])
    (cleanTargetMoves M) (fun _ _ _ => (hall _ _ _).2.2.1)
    (cleanTargetPre M emptyAns) (fun _ _ _ => (hall _ _ _).2.2.2), fun _ _ _ => (hall _ _ _).2.1⟩

private theorem cleanLmtTM_spec (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} {b : Bool} {t s : ℕ} (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    ∃ T : ℕ, (cleanLmtTM M emptyAns).ComputesTidilyInTimeAndSpace input [b] T
      (2 * (k + 1) * (2 * s + 5)) := by
  obtain ⟨T, hSt, hR, hNb, _, hNF⟩ := lmtTM_spec_reaches_haltFinal M emptyAns hM hempty
  have hno j (hj : j < T) : ¬isLmtStop ((lmtTM M emptyAns).runFrom _ j) := fun h => h.elim
    (fun ⟨a, ha⟩ => hNF j hj a ha) fun ⟨fe, hfe, hne⟩ => hNb (j + 1) (Nat.succ_pos j) hj
    ((congrArg Cfg.state ((runFrom_succ _ j).trans (step_of_state hfe))).trans
      ((lmtTM_tr_boot_and_scanBit M emptyAns _ _ _).1.mpr ⟨fe, rfl, hne⟩))
  obtain ⟨hEq, hprev⟩ := cleanLmtTM_fwd_run M emptyAns input T hno
  obtain ⟨hhalt, hbwd⟩ := cleanLmtTM_bwd_run M emptyAns input hSt
    (by simpa only [hSt, Option.map_some] using hEq) fun j hj => ⟨(hprev j hj).1, (hprev j hj).2.2⟩
  exact ⟨3 * T + 2, computesTidily_iff_runFrom.mpr ⟨initCfg_eq_wordsCfg _ ▸ hhalt,
    initCfg_eq_wordsCfg _ ▸ by
      simpa only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        show (((s + 2 : ℕ) : ℤ) + 1 - -((s + 2 : ℕ) : ℤ)).toNat = 2 * s + 5 by omega, ← two_mul]
        using MultiTapeNTM.RunPath.space_le_sum_card
          (MultiTapeNTM.RunPath.ofDeterministic (cleanLmtTM M emptyAns) _ (3 * T + 2))
          (S := fun _ => Finset.Icc (-((s + 2 : ℕ) : ℤ)) ((s + 2 : ℕ) : ℤ)) fun _ ⟨i, hi⟩ j =>
            hi ▸ if h1 : i.val ≤ T then Finset.mem_Icc.mpr (congrArg (Cfg.workTapePos · j)
              (cleanLmtTM_fwd_run M emptyAns input i.val fun m hm => hno m (by omega)).1 ▸
              hR i.val h1 j)
            else let ⟨m, hm, hp⟩ := (hbwd i.val (by omega)).2 (Nat.lt_succ_iff.mp i.isLt)
              Finset.mem_Icc.mpr (congrFun hp j ▸ hR m hm j)⟩⟩

end CleanUncompute

open scoped Classical in
private theorem DSPACE_subset_CleanRevSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    DSPACE enc s ⊆ CleanRevSPACE enc s := by
  rintro A ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩
  have _ : Fintype State := Fintype.ofFinite State
  let eA := Function.extend enc (indicator A) (fun _ => false) []
  have hC (a : α) := cleanLmtTM_spec (padOneTape tm) eA (padOneTape_spec tm (htm a)) fun h => by
    simpa only [eA, ← h] using enc.injective.extend_apply (indicator A) (fun _ => false) a
  let f (n : ℕ) (v : List.Vector Bool n) :=
    Function.extend enc (fun a => Classical.choose (hC a)) (fun _ => 0) v.val
  obtain ⟨hrev, hne⟩ := cleanLmtTM_isReversible_and_ne_boot (padOneTape tm) eA
  refine ⟨4 * (k + 1) * c₁, 4 * (k + 1) * c₂ + 14 * (k + 1), fun n => Finset.univ.sup (f n),
    _, _, inferInstance, cleanLmtTM (padOneTape tm) eA, hrev,
    fun _ c hl _ hs => (Option.ne_none_iff_exists'.mp hl).elim fun q hq => hne q _ _ <| by
      simpa [step_of_state hq, MultiTapeNTM.initCfg, Cfg.init, cleanLmtTM] using
        congrArg Cfg.state hs,
    fun a => (Classical.choose_spec (hC a)).mono (by
      simpa only [f, enc.injective.extend_apply] using
        Finset.le_sup (f := f (enc a).length) (Finset.mem_univ ⟨enc a, rfl⟩)) (le_of_eq (by ring))⟩

/-- **Lange-McKenzie-Tapp (2000), clean reverse-halting space equality**: clean, reverse-halting
reversible deterministic space equals deterministic space, `CleanRevSPACE enc s = DSPACE enc s`,
for every space bound `s : ℕ → ℕ` (without space-constructibility or `log₂ ≤ s`, for languages /
Boolean indicators; cf. [LangeMcKenzieTapp2000, Sections 2.1-2.2 and Section 3.2 Theorem 3.3 and
Remarks]). -/
theorem CleanRevSPACE_eq_DSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) :
    CleanRevSPACE enc s = DSPACE enc s :=
  Set.Subset.antisymm (CleanRevSPACE_subset_RevSPACE.trans RevSPACE_subset_DSPACE)
    DSPACE_subset_CleanRevSPACE

/-- **Lange-McKenzie-Tapp (2000), clean reverse-halting logarithmic space**:
`CleanRevL enc = L enc` [LangeMcKenzieTapp2000, Sections 2.1-2.2 and Section 3.2 Theorem 3.3 and
Remarks]. -/
theorem CleanRevL_eq_L {α : Type} (enc : α ↪ List Bool) : CleanRevL enc = L enc := by
  ext A
  rw [mem_L_iff_mem_DSPACE, CleanRevL, CleanRevSPACE_eq_DSPACE]

/-- **Lange-McKenzie-Tapp (2000), clean reverse-halting polynomial space**:
`CleanRevPSPACE enc = PSPACE enc` [LangeMcKenzieTapp2000, Sections 2.1-2.2 and Section 3.2
Theorem 3.3 and Remarks]. -/
theorem CleanRevPSPACE_eq_PSPACE {α : Type*} (enc : α ↪ List Bool) :
    CleanRevPSPACE enc = PSPACE enc := by
  ext A
  rw [mem_PSPACE_iff_exists_mem_DSPACE, CleanRevPSPACE]
  simp only [Set.mem_ofPred_eq, CleanRevSPACE_eq_DSPACE]

/-- Uncleaned (dirty-halting) corollary of `CleanRevSPACE_eq_DSPACE`:
`RevSPACE enc s = DSPACE enc s`, for every space bound `s : ℕ → ℕ`. Note that `RevSPACE` permits
work-tape garbage and unreset heads on individual witnesses; see `CleanRevSPACE_eq_DSPACE` for the
clean, reverse-halting reversible space equality [LangeMcKenzieTapp2000]. -/
theorem RevSPACE_eq_DSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) :
    RevSPACE enc s = DSPACE enc s :=
  Set.Subset.antisymm RevSPACE_subset_DSPACE
    (CleanRevSPACE_eq_DSPACE enc s ▸ CleanRevSPACE_subset_RevSPACE)

/-- Uncleaned (dirty-halting) corollary of `CleanRevL_eq_L`: `RevL enc = L enc`. Note that `RevL`
permits work-tape garbage and unreset heads on individual witnesses; see `CleanRevL_eq_L` for the
clean, reverse-halting equality [LangeMcKenzieTapp2000]. -/
theorem RevL_eq_L {α : Type} (enc : α ↪ List Bool) : RevL enc = L enc := by
  ext A
  rw [mem_L_iff_mem_DSPACE, RevL, RevSPACE_eq_DSPACE]

/-- Uncleaned (dirty-halting) corollary of `CleanRevPSPACE_eq_PSPACE`: `RevPSPACE enc = PSPACE enc`.
Note that `RevPSPACE` permits work-tape garbage and unreset heads on individual witnesses; see
`CleanRevPSPACE_eq_PSPACE` for the clean, reverse-halting equality [LangeMcKenzieTapp2000]. -/
theorem RevPSPACE_eq_PSPACE {α : Type} (enc : α ↪ List Bool) : RevPSPACE enc = PSPACE enc := by
  ext A
  rw [mem_PSPACE_iff_exists_mem_DSPACE, RevPSPACE]
  simp only [Set.mem_ofPred_eq, RevSPACE_eq_DSPACE]

-- Direct concrete non-vacuity witness for `CleanRevSPACE`, `CleanRevL`, and `CleanRevPSPACE`:
-- the non-constant language `{w | w.head? = some true}` is decided cleanly and reverse-haltingly
-- by a 1-state, 0-work-tape `IsReversible` machine reading its input head.
private example :
    let headTrue : Set (List Bool) := {w | w.head? = some true}
    headTrue ∈ CleanRevSPACE (Function.Embedding.refl (List Bool)) (fun _ => 0) ∧
      headTrue ∈ CleanRevL (Function.Embedding.refl (List Bool)) ∧
      headTrue ∈ CleanRevPSPACE (Function.Embedding.refl (List Bool)) := by
  intro headTrue
  let tm : MultiTapeTM 0 Bool Unit :=
    ofTr () fun _ inp _ =>
      { inputTape := 0, workTapes := Fin.elim0, output := some (inp == some true), state := none }
  have hrev : tm.IsReversible := by
    refine ⟨fun input t => ?_, fun {input c₁ c₂} h1 h2 _ _ hstep => ?_⟩
    · cases t with
      | zero => exact noInputClamp_of_zero_move (q := ()) rfl (by simp [tm])
      | succ _ =>
        have hh : (tm.runFrom (tm.initCfg input) 1).Halted := by
          rw [runFrom, Function.iterate_one, step_of_state (q := ()) rfl]
          simp [Cfg.Halted, Action.apply_state, tm]
        rw [runFrom_eq_of_halt tm _ (Nat.succ_le_succ (Nat.zero_le _)) hh, NoInputClamp, hh]
        trivial
    · obtain ⟨⟨⟩, hq₁⟩ := Option.ne_none_iff_exists'.mp h1
      obtain ⟨⟨⟩, hq₂⟩ := Option.ne_none_iff_exists'.mp h2
      rw [step_of_state hq₁, step_of_state hq₂] at hstep
      have hip : c₁.inputPos = c₂.inputPos := by
        simpa [tm, Action.apply_inputPos] using congrArg Cfg.inputPos hstep
      have hout : c₁.output = c₂.output := by
        simpa [tm, Action.apply_output, Cfg.inputSymbol_eq_inputAt, hip] using
          congrArg Cfg.output hstep
      exact Cfg.ext (hq₁.trans hq₂.symm) hip (funext fun i => Fin.elim0 i)
        (funext fun i => Fin.elim0 i) hout
  have hrh : ∀ (input : List Bool) (c : Cfg 0 Bool Unit input),
      ¬c.Halted → tm.NoInputClamp c → tm.step c ≠ tm.initCfg input := fun _ c hl _ h => by
    obtain ⟨⟨⟩, hq⟩ := Option.ne_none_iff_exists'.mp hl
    have hst : (none : Option Unit) = some () := by
      simpa [step_of_state hq, tm] using congrArg Cfg.state h
    cases hst
  have htidy (w : List Bool) :
      tm.ComputesTidilyInTimeAndSpace w [indicator headTrue w] 1 0 := by
    refine computesTidily_iff_runFrom.mpr ⟨?_, by simp [MultiTapeNTM.RunPath.space]⟩
    rw [← initCfg_eq_wordsCfg, runFrom, Function.iterate_one, step_of_state (q := ()) rfl]
    refine Cfg.ext (by simp [tm, Action.apply_state, wordsCfg])
      (by simp [tm, Action.apply_inputPos, wordsCfg])
      (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i) ?_
    cases w with
    | nil => simp [tm, Action.apply_output, Cfg.inputSymbol_eq_inputAt, headTrue, indicator]
    | cons b bs =>
      cases b <;> simp [tm, Action.apply_output, headTrue, indicator]
  have hmem (s : ℕ → ℕ) : headTrue ∈ CleanRevSPACE (Function.Embedding.refl (List Bool)) s :=
    ⟨0, 0, fun _ => 1, 0, Unit, inferInstance, tm, hrev, hrh, fun w => by
      simpa only [Function.Embedding.refl_apply, encBool_apply, zero_mul, add_zero] using htidy w⟩
  exact ⟨hmem _, hmem _, ⟨0, hmem _⟩⟩

end Cslib.Complexity
