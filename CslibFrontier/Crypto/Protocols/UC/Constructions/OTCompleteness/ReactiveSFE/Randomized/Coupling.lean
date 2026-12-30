/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Operation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Coupling
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Probability.BitString.List.Xor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Multi-Round Reactive SFE: Multi-Round Tape-Share Coupling

Original library coupling (no cited theorem) fixing an honest party `i₀` and tracking the ideal
`ReactiveRandSFEState n` together with all recorded per-round tape shares `ghost : ℕ → Fin n → List
Bool`. The conditional distribution of `i₀`'s shares across rounds `0, …, R - 1` is the independent
product `reactiveRandProdPMF (roundPosterior …) R`: uniform `BitString.uniformList (wRand κ)` until
all `n` parties have submitted round `r`, and concentrated on
`tapes[r] ⊕ otherTapes (wRand κ) i₀ (ghost r)` once round `r` is complete. Factoring coordinate
`r₀ < R` out of the product (`reactiveRandProdPMF_split`) reduces each submission step to
single-round XOR invariance (`BitString.uniformList_bind_listXor_left`), while queries agree
pointwise across all rounds `t ≤ r` by `reactiveRandDetF_eq_of_length`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandProdPMF`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost`, `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.step`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.toReal`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.roundPosterior`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.tapesPosterior`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.Valid`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandOp.Admissible`: multi-round ghost state, product
  posterior, invariant, and adversary admissibility.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveRandProdPMF_congr`,
  `Cslib.Crypto.Protocols.UC.mem_support_reactiveRandProdPMF`,
  `Cslib.Crypto.Protocols.UC.reactiveRandProdPMF_split`: congruence, support characterization, and
  single-coordinate splitting for `reactiveRandProdPMF`.
* `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.eval_step_ideal`: projecting out `ghost` recovers
  `ReactiveRandOp.idealStep`.
* `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.detQuery_toReal`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.bind_tapesPosterior_realStep`: pointwise poll
  agreement and intertwining of `ReactiveRandGhost.step` with `ReactiveRandOp.realStep` under
  `tapesPosterior`.
* `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.valid_step`: every admissible step preserves
  `ReactiveRandGhost.Valid`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): coin-sharing reduction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Finite product PMF over round coordinates -/

/-- Independent product of `p 0, …, p (R - 1)` on finitely supported functions `ℕ → List Bool`. -/
@[expose] noncomputable def reactiveRandProdPMF (p : ℕ → PMF (List Bool)) :
    ℕ → PMF (ℕ → List Bool)
  | 0 => PMF.pure (fun _ => [])
  | R + 1 => (reactiveRandProdPMF p R).bind fun ts => (p R).map fun t => Function.update ts R t

/-- `reactiveRandProdPMF p₁ R` and `reactiveRandProdPMF p₂ R` agree when `p₁` and `p₂` agree on
every coordinate `r < R`. -/
theorem reactiveRandProdPMF_congr {p₁ p₂ : ℕ → PMF (List Bool)} {R : ℕ}
    (h : ∀ r < R, p₁ r = p₂ r) : reactiveRandProdPMF p₁ R = reactiveRandProdPMF p₂ R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simp only [reactiveRandProdPMF, ih fun r hr => h r (Nat.lt_succ_of_lt hr),
      h R (Nat.lt_succ_self R)]

/-- Every function in the support of `reactiveRandProdPMF p R` lands in `(p r).support` for each
`r < R`. -/
theorem mem_support_reactiveRandProdPMF {p : ℕ → PMF (List Bool)} {R : ℕ} {ts : ℕ → List Bool}
    (hts : ts ∈ (reactiveRandProdPMF p R).support) : ∀ r < R, ts r ∈ (p r).support := by
  induction R generalizing ts with
  | zero =>
    intro _ hr
    omega
  | succ R ih =>
    rw [reactiveRandProdPMF, PMF.mem_support_bind_iff] at hts
    obtain ⟨ts', hts', hstep⟩ := hts
    rw [PMF.mem_support_map_iff] at hstep
    obtain ⟨t, ht, rfl⟩ := hstep
    intro r hr
    by_cases hR : r = R
    · subst hR
      simpa only [Function.update_self] using ht
    · rw [Function.update_of_ne hR]
      exact ih hts' r (by omega)

/-- Factor coordinate `r₀ < R` out of `reactiveRandProdPMF p R` as an independent draw from
`p r₀`. -/
theorem reactiveRandProdPMF_split (p : ℕ → PMF (List Bool)) {R r₀ : ℕ} (hr₀ : r₀ < R) :
    reactiveRandProdPMF p R =
      (reactiveRandProdPMF (Function.update p r₀ (PMF.pure [])) R).bind fun ts =>
        (p r₀).map fun t => Function.update ts r₀ t := by
  induction R with
  | zero => omega
  | succ R ih =>
    by_cases heq : r₀ = R
    · subst heq
      have hc : reactiveRandProdPMF (Function.update p r₀ (PMF.pure [])) r₀ =
          reactiveRandProdPMF p r₀ :=
        reactiveRandProdPMF_congr fun r hr => Function.update_of_ne (Nat.ne_of_lt hr) ..
      simp only [reactiveRandProdPMF, hc, Function.update_self, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun ts => ?_)
      simp only [PMF.map, Function.update_idem]
    · have hlt : r₀ < R := by omega
      have hne : R ≠ r₀ := fun h => heq h.symm
      simp only [reactiveRandProdPMF, Function.update_of_ne hne]
      rw [ih hlt]
      simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun ts => ?_)
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun tR => congrArg (PMF.bind _) (funext fun tr => ?_))
      rw [Function.update_comm hne]

/-! ### Multi-round ghost state, invariant, and coupling -/

/-- Ghost state pairing the ideal randomized state with all recorded per-round tape shares. -/
structure ReactiveRandGhost (n : ℕ) : Type where
  /-- Ideal randomized reactive SFE state. -/
  ideal : ReactiveRandSFEState n
  /-- Recorded tape share per `(round, party)`. -/
  ghost : ℕ → Fin n → List Bool

section Coupling

variable {n : ℕ} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool)

/-- Ghost step corresponding to one `ReactiveRandOp`. -/
@[expose] def ReactiveRandGhost.step (κ : ℕ) (op : ReactiveRandOp n) (g : ReactiveRandGhost n) :
    ProbComp (ReactiveSFEIdealR n × ReactiveRandGhost n) :=
  match op with
  | .noop => pure (.inl none, g)
  | .submit r i x t => do
    let ri ← t.elim (BitString.uniformBits (wRand κ)) pure
    let y ← g.ideal.onInput cfg F i (.input r x)
    pure (.inl none, ⟨y.2,
      if r < cfg.maxRounds g.ideal.base.secParam ∧ x.length = cfg.wIn g.ideal.base.secParam ∧
          g.ideal.base.inputs.lookup (r, i) = none then
        Function.update g.ghost r (Function.update (g.ghost r) i ri)
      else g.ghost⟩)
  | .poll r i => do
    let y ← g.ideal.onInput cfg F i (.query r)
    pure (.inl y.1, ⟨y.2, g.ghost⟩)
  | .back q => pure (.inr (g.ideal.onBackdoor cfg q).1, ⟨(g.ideal.onBackdoor cfg q).2, g.ghost⟩)

/-- Forgetting the recorded ghost shares recovers `ReactiveRandOp.idealStep`. -/
theorem ReactiveRandGhost.eval_step_ideal (κ : ℕ) (op : ReactiveRandOp n)
    (g : ReactiveRandGhost n) :
    (g.step cfg wRand F κ op).eval.map (fun y => (y.1, y.2.ideal)) =
      ReactiveRandOp.idealStep cfg F op g.ideal := by
  cases op with
  | noop | back _ => exact PMF.pure_map _ _
  | submit _ _ _ _ =>
    simp only [ReactiveRandGhost.step, ReactiveRandOp.idealStep, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact (PMF.bind_const _ _).trans rfl
  | poll _ _ =>
    simp only [ReactiveRandGhost.step, ReactiveRandOp.idealStep, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl

/-- Deterministic real state reconstructed from a ghost state and `i₀`'s per-round share table
`ts : ℕ → List Bool`. -/
@[expose] def ReactiveRandGhost.toReal (i₀ : Fin n) (g : ReactiveRandGhost n)
    (ts : ℕ → List Bool) : ReactiveSFEState n :=
  { g.ideal.base with
    inputs := g.ideal.base.inputs.map fun ((r, j), v) =>
      ((r, j), v ++ if j = i₀ then ts r else g.ghost r j) }

private theorem toReal_lookup (i₀ : Fin n) (g : ReactiveRandGhost n) (ts : ℕ → List Bool)
    (r : ℕ) (j : Fin n) :
    (g.toReal i₀ ts).inputs.lookup (r, j) =
      (g.ideal.base.inputs.lookup (r, j)).map (· ++ if j = i₀ then ts r else g.ghost r j) := by
  let f (k : ℕ × Fin n) (v : List Bool) := v ++ if k.2 = i₀ then ts k.1 else g.ghost k.1 k.2
  have hm : (g.toReal i₀ ts).inputs = g.ideal.base.inputs.map fun e => (e.1, f e.1 e.2) :=
    List.map_congr_left fun ((_, _), _) _ => rfl
  rw [hm]
  exact Cslib.ForMathlib.List.lookup_map_pair f g.ideal.base.inputs (r, j)

private theorem toReal_prefixSubmitted (i₀ : Fin n) (g : ReactiveRandGhost n)
    (ts : ℕ → List Bool) (r : ℕ) :
    (g.toReal i₀ ts).prefixSubmitted r = g.ideal.base.prefixSubmitted r := by
  simp [ReactiveSFEState.prefixSubmitted, toReal_lookup]

/-- Single-round conditional distribution of `i₀`'s share in round `r`. -/
@[expose] noncomputable def ReactiveRandGhost.roundPosterior (b : ℕ) (i₀ : Fin n)
    (g : ReactiveRandGhost n) (r : ℕ) : PMF (List Bool) :=
  if g.ideal.base.roundSubmitted r then
    PMF.pure (BitString.listXor b [g.ideal.tapes.getD r [],
      RandSFEGhost.otherTapes b i₀ (g.ghost r)])
  else BitString.uniformList b

/-- Independent product posterior of `i₀`'s shares across rounds `0, …, R - 1`. -/
@[expose] noncomputable def ReactiveRandGhost.tapesPosterior (R b : ℕ) (i₀ : Fin n)
    (g : ReactiveRandGhost n) : PMF (ℕ → List Bool) :=
  reactiveRandProdPMF (g.roundPosterior b i₀) R

/-- Reachable length invariant for `ReactiveRandGhost`. -/
structure ReactiveRandGhost.Valid (κ : ℕ) (i₀ : Fin n) (g : ReactiveRandGhost n) : Prop where
  /-- Captured security parameter equals `κ`. -/
  secParam_eq : g.ideal.base.secParam = κ
  /-- Every recorded input has length `cfg.wIn κ`. -/
  inputs_length : ∀ r i v, g.ideal.base.inputs.lookup (r, i) = some v → v.length = cfg.wIn κ
  /-- Pre-allocated tape list length equals `cfg.maxRounds κ`. -/
  tapes_length : g.ideal.tapes.length = cfg.maxRounds κ
  /-- Every tape slot `< cfg.maxRounds κ` has length `wRand κ`. -/
  tapes_entry : ∀ r < cfg.maxRounds κ, (g.ideal.tapes.getD r []).length = wRand κ
  /-- Every recorded non-`i₀` ghost share has length `wRand κ`. -/
  ghost_length : ∀ r i, i ≠ i₀ → (g.ideal.base.inputs.lookup (r, i)).isSome →
    (g.ghost r i).length = wRand κ

/-- An activation is admissible for honest party `i₀` if any adversary-chosen share has length `b`
and belongs to a party other than `i₀`. -/
@[expose] def ReactiveRandOp.Admissible (b : ℕ) (i₀ : Fin n) : ReactiveRandOp n → Prop
  | .submit _ i _ (some r) => r.length = b ∧ i ≠ i₀
  | _ => True

private theorem eval_drawTape (b : ℕ) (t : Option (List Bool)) :
    (t.elim (BitString.uniformBits b) pure).eval = randSFETapeLaw b t := by
  cases t <;> simp [randSFETapeLaw]

private theorem length_mem_tapeLaw {b : ℕ} {i₀ : Fin n} {r : ℕ} {i : Fin n} {x : List Bool}
    {t : Option (List Bool)} (h : (ReactiveRandOp.submit r i x t).Admissible b i₀)
    {ri : List Bool} (hri : ri ∈ (randSFETapeLaw b t).support) : ri.length = b := by
  cases t with
  | none => exact BitString.length_of_mem_support_uniformList hri
  | some r' =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hri
    exact h.1

private theorem onBackdoor_inputs (q : ReactiveSFEBackdoor n) (s : ReactiveRandSFEState n) :
    (s.onBackdoor cfg q).2.base.inputs = s.base.inputs := by
  cases q with
  | query _ => rfl
  | abort =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor]
    split_ifs <;> rfl
  | deliver _ _ =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor]
    split_ifs <;> rfl

private theorem onInput_rejected {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x : List Bool}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hrej : ¬(r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
      g.ideal.base.inputs.lookup (r₀, i) = none)) :
    g.ideal.onInput cfg F i (.input r₀ x) = pure (none, g.ideal) := by
  dsimp only [ReactiveRandSFEState.onInput]
  by_cases h : (decide (r₀ < cfg.maxRounds g.ideal.base.secParam) &&
      decide (x.length = cfg.wIn g.ideal.base.secParam) &&
      (g.ideal.base.inputs.lookup (r₀, i)).isNone) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      hg.secParam_eq] at h
    rcases h with ⟨⟨hr, hx⟩, hnone⟩
    exact absurd ⟨hr, hx, hnone⟩ hrej
  · rw [ite_eq_right h]

private theorem detStep_toReal {κ : ℕ} {i₀ : Fin n} {g : ReactiveRandGhost n}
    (hg : g.Valid cfg wRand κ i₀) {ts : ℕ → List Bool}
    (hts : ts ∈ (g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).support)
    {r t : ℕ} (hr : r < cfg.maxRounds κ) (hpre : g.ideal.base.prefixSubmitted r = true)
    (ht : t ≤ r) {st : List Bool} (hst : st.length = cfg.wState κ) :
    reactiveRandDetF n cfg wRand F
        (κ, st ++ (List.ofFn ((g.toReal i₀ ts).roundInputs t)).flatten) =
      F (κ, st ++ (List.ofFn (g.ideal.base.roundInputs t)).flatten ++ g.ideal.tapes.getD t []) := by
  have hts_eq : ts t = BitString.listXor (wRand κ)
      [g.ideal.tapes.getD t [], RandSFEGhost.otherTapes (wRand κ) i₀ (g.ghost t)] := by
    have hrs := (g.ideal.base.roundSubmitted_eq_true t).mpr
      ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht)
    simpa [ReactiveRandGhost.roundPosterior, hrs] using
      mem_support_reactiveRandProdPMF hts t (Nat.lt_of_le_of_lt ht hr)
  have hround : (g.toReal i₀ ts).roundInputs t =
      fun j => g.ideal.base.roundInputs t j ++ Function.update (g.ghost t) i₀ (ts t) j := by
    funext j
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht j)
    dsimp only [ReactiveSFEState.roundInputs]
    rw [toReal_lookup, hv]
    by_cases hj : j = i₀ <;> simp [hj]
  rw [hround, reactiveRandDetF_eq_of_length cfg wRand F κ hst (fun j => ?_) (fun j => ?_),
    hts_eq, listXor_posterior (wRand κ) i₀ (g.ghost t)
      (hg.tapes_entry t (Nat.lt_of_le_of_lt ht hr))]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht j)
    simpa [ReactiveSFEState.roundInputs, hv] using hg.inputs_length t j v hv
  · by_cases hj : j = i₀
    · simp [hj, hts_eq]
    · have hp := (g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht j
      simpa [hj] using hg.ghost_length t j hj hp

/-- On the support of `tapesPosterior`, real deterministic polls agree pointwise with ideal
randomized polls. -/
theorem ReactiveRandGhost.detQuery_toReal {κ : ℕ} {i₀ : Fin n} {g : ReactiveRandGhost n}
    (hg : g.Valid cfg wRand κ i₀) {ts : ℕ → List Bool}
    (hts : ts ∈ (g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).support) (r : ℕ) (i : Fin n) :
    ((g.toReal i₀ ts).onInput (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F) i
      (.query r)).1 =
      if decide (r < cfg.maxRounds g.ideal.base.secParam) then
        if g.ideal.base.delivered.contains (r, i) then
          if g.ideal.base.prefixSubmitted r then
            some (.output (reactiveRandEvalAt (cfg.wState g.ideal.base.secParam)
              (cfg.wOut g.ideal.base.secParam) (fun u => F (g.ideal.base.secParam, u))
              g.ideal.base.roundInputs (fun t => g.ideal.tapes.getD t []) r i))
          else none
        else if g.ideal.base.aborted then some .aborted else none
      else none := by
  have hsec := hg.secParam_eq
  have hsecR : (g.toReal i₀ ts).secParam = κ := hsec
  have hdelR : (g.toReal i₀ ts).delivered = g.ideal.base.delivered := rfl
  have habR : (g.toReal i₀ ts).aborted = g.ideal.base.aborted := rfl
  by_cases hr : r < cfg.maxRounds κ
  · by_cases hdel : g.ideal.base.delivered.contains (r, i) = true
    · by_cases hpre : g.ideal.base.prefixSubmitted r = true
      · have hstEq : ∀ t ≤ r, reactiveSFEStateAt (cfg.wState κ)
            (fun u => reactiveRandDetF n cfg wRand F (κ, u)) (g.toReal i₀ ts).roundInputs t =
            reactiveRandStateAt (cfg.wState κ) (fun u => F (κ, u)) g.ideal.base.roundInputs
              (fun t => g.ideal.tapes.getD t []) t := fun t => by
          induction t with
          | zero => exact fun _ => rfl
          | succ t ih =>
            intro ht
            have hlt : t ≤ r := Nat.le_of_succ_le ht
            simp only [reactiveSFEStateAt, reactiveSFENextState, reactiveRandStateAt,
              reactiveRandNextState, ih hlt,
              detStep_toReal cfg wRand F hg hts hr hpre hlt (length_reactiveRandStateAt ..)]
        rw [ReactiveSFEState.onInput, toReal_prefixSubmitted]
        simp only [reactiveRandDetCfg, hsec, hsecR, hdelR, hr, hdel, hpre, decide_true, ↓reduceIte,
          reactiveSFEEvalAt, reactiveRandEvalAt, hstEq r le_rfl,
          detStep_toReal cfg wRand F hg hts hr hpre le_rfl (length_reactiveRandStateAt ..),
          Fin.val_cast]
      · rw [ReactiveSFEState.onInput, toReal_prefixSubmitted]
        simp only [reactiveRandDetCfg, hsec, hsecR, hdelR, hr, hdel,
          Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, decide_true, ↓reduceIte]
    · rw [ReactiveSFEState.onInput]
      simp only [reactiveRandDetCfg, hsec, hsecR, hdelR, habR, hr,
        Bool.eq_false_iff.mpr hdel, Bool.false_eq_true, decide_true, ↓reduceIte]
      split_ifs <;> rfl
  · rw [ReactiveSFEState.onInput]
    simp only [reactiveRandDetCfg, hsec, hsecR, hr, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem roundPosterior_eq_of_eq {b : ℕ} {i₀ : Fin n} {g₁ g₂ : ReactiveRandGhost n} {r : ℕ}
    (hin : ∀ j, (g₁.ideal.base.inputs.lookup (r, j)).isSome =
      (g₂.ideal.base.inputs.lookup (r, j)).isSome)
    (ht : g₁.ideal.tapes.getD r [] = g₂.ideal.tapes.getD r []) (hg : g₁.ghost r = g₂.ghost r) :
    g₁.roundPosterior b i₀ r = g₂.roundPosterior b i₀ r := by
  simp only [ReactiveRandGhost.roundPosterior, ReactiveSFEState.roundSubmitted, ht, hg]
  congr 2
  exact List.all_congr rfl fun j => hin j

private theorem bind_tapesPosterior_submit_rhs {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x : List Bool}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀) (hr₀ : r₀ < cfg.maxRounds κ)
    (hx : x.length = cfg.wIn κ) (hnone : g.ideal.base.inputs.lookup (r₀, i) = none)
    (ri : List Bool) :
    let b := { g.ideal.base with inputs := ((r₀, i), x) :: g.ideal.base.inputs }
    let gh := Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)
    ((g.ideal.onInput cfg F i (.input r₀ x)).eval.bind fun y =>
      (ReactiveRandGhost.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀ ⟨y.2, gh⟩).map fun ts =>
        ((Sum.inl none : ReactiveSFEIdealR n), (⟨y.2, gh⟩ : ReactiveRandGhost n).toReal i₀ ts)) =
      (reactiveRandProdPMF (Function.update (g.roundPosterior (wRand κ) i₀) r₀ (PMF.pure []))
        (cfg.maxRounds κ)).bind fun ts => (BitString.uniformList (wRand κ)).map fun r =>
          (.inl none, (⟨⟨b, g.ideal.tapes⟩, gh⟩ : ReactiveRandGhost n).toReal i₀
            (Function.update ts r₀ r)) := by
  intro b gh
  have hother (tp : List (List Bool)) (ht : ∀ r ≠ r₀, tp.getD r [] = g.ideal.tapes.getD r []) :
      Function.update (ReactiveRandGhost.roundPosterior (wRand κ) i₀ ⟨⟨b, tp⟩, gh⟩) r₀
        (PMF.pure []) = Function.update (g.roundPosterior (wRand κ) i₀) r₀ (PMF.pure []) :=
    funext fun r => if hrr : r = r₀ then by simp [hrr] else
      (Function.update_of_ne hrr ..).trans <| (roundPosterior_eq_of_eq (fun j => by
        simp only [b, List.lookup_cons_eq_ite,
          show (r, j) ≠ (r₀, i) from (hrr <| congrArg Prod.fst ·), ↓reduceIte])
        (ht r hrr) (Function.update_of_ne hrr ..)).trans (Function.update_of_ne hrr ..).symm
  rw [ReactiveRandSFEState.onInput, ite_eq_left (by simp [hg.secParam_eq, hr₀, hx, hnone])]
  dsimp only
  by_cases hdone : b.roundSubmitted r₀ = true
  · rw [ite_eq_left hdone, ProbComp.eval_map, BitString.eval_uniformBits,
      hg.tapes_entry r₀ hr₀, PMF.bind_map]
    simp only [Function.comp_def, ReactiveRandGhost.tapesPosterior]
    refine (congrArg (PMF.bind _) (funext fun tp => by
      rw [reactiveRandProdPMF_split _ hr₀, hother _ fun _ hne =>
        Cslib.ForMathlib.List.getD_set_ne (Ne.symm hne)]
      dsimp only [b] at hdone
      simp only [ReactiveRandGhost.roundPosterior, hdone, ↓reduceIte,
        Cslib.ForMathlib.List.getD_set_self (hg.tapes_length.symm ▸ hr₀),
        PMF.pure_map, PMF.map_bind, ReactiveRandGhost.toReal]
      rfl)).trans ((PMF.bind_comm ..).trans (congrArg (PMF.bind _) (funext fun ts =>
      BitString.uniformList_bind_listXor_left (wRand κ)
        (RandSFEGhost.otherTapes (wRand κ) i₀ (gh r₀)) fun r => PMF.pure _)))
  · rw [ite_eq_right hdone, ProbComp.eval_pure, PMF.pure_bind, ReactiveRandGhost.tapesPosterior,
      reactiveRandProdPMF_split _ hr₀, hother _ fun _ _ => rfl]
    dsimp only [b] at hdone
    simp only [ReactiveRandGhost.roundPosterior, hdone, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rfl

private theorem bind_tapesPosterior_submit_acc {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x : List Bool}
    {t : Option (List Bool)} {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hop : (ReactiveRandOp.submit r₀ i x t).Admissible (wRand κ) i₀) (hr₀ : r₀ < cfg.maxRounds κ)
    (hx : x.length = cfg.wIn κ) (hnone : g.ideal.base.inputs.lookup (r₀, i) = none) :
    ((g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).bind fun ts =>
      ReactiveRandOp.realStep cfg wRand F (wRand κ) (.submit r₀ i x t) (g.toReal i₀ ts)) =
      (g.step cfg wRand F κ (.submit r₀ i x t)).eval.bind fun y =>
        (y.2.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).map fun ts =>
          (y.1, y.2.toReal i₀ ts) := by
  let b := { g.ideal.base with inputs := ((r₀, i), x) :: g.ideal.base.inputs }
  let gh ri := Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)
  let mk ri r ts : ReactiveSFEIdealR n × ReactiveSFEState n := (.inl none,
    (⟨⟨b, g.ideal.tapes⟩, gh ri⟩ : ReactiveRandGhost n).toReal i₀ (Function.update ts r₀ r))
  have hnr : g.roundPosterior (wRand κ) i₀ r₀ = BitString.uniformList (wRand κ) := by
    simp [ReactiveRandGhost.roundPosterior, Bool.eq_false_iff.mpr fun h => by
      simpa [hnone] using (g.ideal.base.roundSubmitted_eq_true r₀).mp h i]
  simp only [ReactiveRandGhost.step, ProbComp.eval_bind, ProbComp.eval_pure, eval_drawTape,
    hg.secParam_eq, hr₀, hx, hnone, and_self, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
    ReactiveRandOp.realStep]
  rw [ReactiveRandGhost.tapesPosterior, reactiveRandProdPMF_split _ hr₀, hnr, PMF.bind_bind]
  trans (randSFETapeLaw (wRand κ) t).bind fun ri =>
      (reactiveRandProdPMF (Function.update (g.roundPosterior (wRand κ) i₀) r₀ (PMF.pure []))
        (cfg.maxRounds κ)).bind fun ts => (BitString.uniformList (wRand κ)).map (mk ri · ts)
  swap
  · exact congrArg (PMF.bind _) (funext fun ri =>
      (bind_tapesPosterior_submit_rhs cfg wRand F hg hr₀ hx hnone ri).symm)
  rw [PMF.bind_comm (randSFETapeLaw (wRand κ) t)]
  refine congrArg (PMF.bind _) (funext fun ts => ?_)
  simp only [PMF.bind_map, Function.comp_def]
  trans (BitString.uniformList (wRand κ)).bind fun r =>
      (randSFETapeLaw (wRand κ) t).bind fun ri => PMF.pure (mk ri (if i = i₀ then ri else r) ts)
  · refine congrArg (PMF.bind _) (funext fun r => Probability.PMF.bind_congr_on_support _ _ _
      fun ri hri => by
        rw [ReactiveSFEState.onInput, toReal_lookup]
        simp only [reactiveRandDetCfg, hnone, hg.secParam_eq, hr₀, List.length_append, hx,
          length_mem_tapeLaw hop hri, decide_true, Option.map_none, Option.isNone_none,
          Bool.and_self, ↓reduceIte, ReactiveRandGhost.toReal, List.map_cons, mk, b, gh]
        refine congrArg (fun inp => PMF.pure ((Sum.inl none : ReactiveSFEIdealR n),
          ({ g.ideal.base with secParam := κ, inputs := inp } : ReactiveSFEState n)))
          (congrArg₂ List.cons (by by_cases hi : i = i₀ <;> simp [hi])
            (List.map_congr_left fun ((r', j), _) he => ?_))
        have hne := bne_iff_ne.mp (List.lookup_eq_none_iff.mp hnone _ he)
        by_cases hr' : r' = r₀
        · have hji : j ≠ i := fun h => hne (Prod.ext hr'.symm h.symm)
          by_cases hj : j = i₀ <;> by_cases hi : i = i₀ <;>
            first | exact absurd (hj.trans hi.symm) hji | simp [hr', hj, hi, hji]
        · by_cases hj : j = i₀ <;> simp [hr', hj])
  · by_cases hi : i = i₀
    · subst hi
      cases t with
      | some _ => exact absurd rfl hop.2
      | none =>
        have hR ri r : mk ri r ts = mk (g.ghost r₀ i) r ts :=
          congrArg (fun inp => ((Sum.inl none : ReactiveSFEIdealR n), { b with inputs := inp }))
            (List.map_congr_left fun (p : (ℕ × Fin n) × List Bool) _ => by
              rcases p with ⟨⟨r', j⟩, _⟩
              by_cases h1 : j = i
              · simp [h1]
              · by_cases h2 : r' = r₀ <;> simp [gh, h1, h2])
        simp only [randSFETapeLaw, Option.elim_none, ite_true, hR, PMF.map, PMF.bind_const,
          Function.comp_def]
    · exact (congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _)
        (funext fun _ => by simp only [hi, ↓reduceIte, Function.comp_def]))).trans
        (PMF.bind_comm ..)

/-- The product posterior `tapesPosterior` commutes with every admissible `ReactiveRandOp`. -/
theorem ReactiveRandGhost.bind_tapesPosterior_realStep {κ : ℕ} {i₀ : Fin n} {op : ReactiveRandOp n}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hop : op.Admissible (wRand κ) i₀) :
    ((g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).bind fun ts =>
      ReactiveRandOp.realStep cfg wRand F (wRand κ) op (g.toReal i₀ ts)) =
      (g.step cfg wRand F κ op).eval.bind fun y =>
        (y.2.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).map fun ts =>
          (y.1, y.2.toReal i₀ ts) := by
  cases op with
  | noop =>
    simp only [ReactiveRandGhost.step, ReactiveRandOp.realStep, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  | submit r₀ i x t =>
    by_cases hacc : r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
        g.ideal.base.inputs.lookup (r₀, i) = none
    · exact bind_tapesPosterior_submit_acc cfg wRand F hg hop hacc.1 hacc.2.1 hacc.2.2
    · simp only [ReactiveRandGhost.step, hg.secParam_eq, hacc, ↓reduceIte,
        onInput_rejected cfg wRand F hg hacc, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_const, ReactiveRandOp.realStep]
      refine congrArg (PMF.bind _) (funext fun ts => (Probability.PMF.bind_congr_on_support _ _
        (fun _ => PMF.pure ((Sum.inl none : ReactiveSFEIdealR n), g.toReal i₀ ts))
        fun ri hri => ?_).trans (PMF.bind_const _ _))
      dsimp only [ReactiveSFEState.onInput, reactiveRandDetCfg]
      split_ifs with h
      · rw [toReal_lookup] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append,
          length_mem_tapeLaw hop hri, Nat.add_right_cancel_iff, Option.isNone_map,
          Option.isNone_iff_eq_none, ReactiveRandGhost.toReal, hg.secParam_eq] at h
        exact absurd ⟨h.1.1, h.1.2, h.2⟩ hacc
      · rfl
  | poll r i =>
    simp only [ReactiveRandGhost.step, ReactiveRandSFEState.onInput, ReactiveRandOp.realStep]
    split_ifs
    all_goals
      simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => congrArg PMF.pure <|
        Prod.ext (congrArg Sum.inl ((g.detQuery_toReal cfg wRand F hg hts r i).trans (by simp_all)))
          rfl
  | back q =>
    have hpost : (⟨(g.ideal.onBackdoor cfg q).2, g.ghost⟩ : ReactiveRandGhost n).tapesPosterior
        (cfg.maxRounds κ) (wRand κ) i₀ = g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀ :=
      reactiveRandProdPMF_congr fun r _ =>
        roundPosterior_eq_of_eq (fun j => by rw [onBackdoor_inputs]) rfl rfl
    simp only [ReactiveRandGhost.step, ProbComp.eval_pure, PMF.pure_bind, hpost,
      ReactiveRandOp.realStep, PMF.map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ts => congrArg PMF.pure ?_)
    cases q with
    | abort =>
      by_cases hca : g.ideal.base.canAbort = true <;>
        simp [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor,
          ReactiveRandGhost.toReal, hca]
    | query r =>
      have hsub : (fun i => ((g.toReal i₀ ts).inputs.lookup (r, i)).isSome) =
          fun i => (g.ideal.base.inputs.lookup (r, i)).isSome :=
        funext fun i => by rw [toReal_lookup, Option.isSome_map]
      simp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor,
        ReactiveSFEState.roundStatus, reactiveRandDetCfg, hsub]
      by_cases hr : r < cfg.maxRounds g.ideal.base.secParam <;>
        simp [hr, ReactiveRandGhost.toReal]
    | deliver r j =>
      dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor, reactiveRandDetCfg]
      rw [toReal_prefixSubmitted]
      by_cases hc : (decide (r < cfg.maxRounds g.ideal.base.secParam) && !g.ideal.base.aborted &&
          g.ideal.base.prefixSubmitted r) = true <;>
        simp [hc, ReactiveRandGhost.toReal]

private theorem onBackdoor_secParam (q : ReactiveSFEBackdoor n) (s : ReactiveRandSFEState n) :
    (s.onBackdoor cfg q).2.base.secParam = s.base.secParam := by
  cases q with
  | query _ => rfl
  | abort | deliver _ _ =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor]
    split_ifs <;> rfl

/-- Every admissible `ReactiveRandOp` preserves `ReactiveRandGhost.Valid`. -/
theorem ReactiveRandGhost.valid_step {κ : ℕ} {i₀ : Fin n} {op : ReactiveRandOp n}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hop : op.Admissible (wRand κ) i₀) {y : ReactiveSFEIdealR n × ReactiveRandGhost n}
    (hy : y ∈ (g.step cfg wRand F κ op).eval.support) : y.2.Valid cfg wRand κ i₀ := by
  cases op with
  | noop => exact (PMF.mem_support_pure_iff _ _).mp hy ▸ hg
  | poll r i =>
    supp_cases hy [ReactiveRandGhost.step] with ⟨y', hy', rfl⟩
    dsimp only [ReactiveRandSFEState.onInput] at hy'
    split_ifs at hy' <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy' <;> exact hg
  | back q =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    have hin := onBackdoor_inputs cfg q g.ideal
    exact ⟨(onBackdoor_secParam cfg q g.ideal).trans hg.secParam_eq,
      fun r j v hv => hg.inputs_length r j v (hin ▸ hv),
      hg.tapes_length, hg.tapes_entry, fun r j h0 hj => hg.ghost_length r j h0 (hin ▸ hj)⟩
  | submit r₀ i x t =>
    supp_cases hy [ReactiveRandGhost.step, eval_drawTape] with ⟨ri, hri, y', hy', rfl⟩
    by_cases hacc : r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
        g.ideal.base.inputs.lookup (r₀, i) = none
    · rcases hacc with ⟨hr₀, hx, hnone⟩
      simp only [hg.secParam_eq, hr₀, hx, hnone, and_self, ↓reduceIte]
      rw [ReactiveRandSFEState.onInput,
        ite_eq_left (by simp [hg.secParam_eq, hr₀, hx, hnone])] at hy'
      obtain ⟨hbase, htlen, htentry⟩ : y'.2.base =
            { g.ideal.base with inputs := ((r₀, i), x) :: g.ideal.base.inputs } ∧
          y'.2.tapes.length = cfg.maxRounds κ ∧
          ∀ r < cfg.maxRounds κ, (y'.2.tapes.getD r []).length = wRand κ := by
        dsimp only at hy'
        split_ifs at hy'
        · rw [ProbComp.eval_map, BitString.eval_uniformBits, PMF.mem_support_map_iff] at hy'
          obtain ⟨tp, htp, rfl⟩ := hy'
          refine ⟨rfl, by simpa using hg.tapes_length, fun r hr => ?_⟩
          by_cases hrr : r₀ = r
          · subst hrr
            simpa only [Cslib.ForMathlib.List.getD_set_self (hg.tapes_length.symm ▸ hr)] using
              (BitString.length_of_mem_support_uniformList htp).trans (hg.tapes_entry r₀ hr)
          · simpa only [Cslib.ForMathlib.List.getD_set_ne hrr] using hg.tapes_entry r hr
        · exact (PMF.mem_support_pure_iff _ _).mp hy' ▸ ⟨rfl, hg.tapes_length, hg.tapes_entry⟩
      refine ⟨hbase ▸ hg.secParam_eq, fun r j v hv => ?_, htlen, htentry, fun r j h0 hj => ?_⟩
      · rw [hbase, List.lookup_cons_eq_ite] at hv
        split_ifs at hv
        · exact (Option.some.inj hv).symm ▸ hx
        · exact hg.inputs_length r j v hv
      · rw [hbase, List.lookup_cons_eq_ite] at hj
        split_ifs at hj with hkey
        · rcases Prod.mk.inj hkey with ⟨rfl, rfl⟩
          simpa [Function.update_self] using length_mem_tapeLaw hop hri
        · by_cases hrr : r = r₀
          · subst hrr
            simpa [Function.update_self, Function.update_of_ne (fun h => hkey (congrArg (r, ·) h))]
              using hg.ghost_length r j h0 hj
          · simpa [Function.update_of_ne hrr] using hg.ghost_length r j h0 hj
    · rw [onInput_rejected cfg wRand F hg hacc] at hy'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      simp only [hg.secParam_eq, hacc, ↓reduceIte]
      exact hg

end Coupling

end Cslib.Crypto.Protocols.UC

end
