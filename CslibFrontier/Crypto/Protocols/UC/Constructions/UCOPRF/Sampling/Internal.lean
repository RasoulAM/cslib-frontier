/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Tactic.SuppCases

/-!
# Internal Sampling-Bridge Combinators for `2HashDH` UC OPRF

Support-preserving dyadic `CloseTo` combinators and the shared query-bounded / reply-windowed
`ProbOracleComp.runWith` lifting lemmas used by `UCOPRF.Sampling.Protocol` and
`UCOPRF.Sampling.Simulator` (part of `#8377`, `#11047`, `#10521`). Imported privately by those two
submodules and not re-exported by `UCOPRF.Sampling`.

Tracking `μ.support ⊆ ν.support` alongside `CloseTo μ ν (k / 2 ^ κ)` transfers `OPRFReplyFits` and
state invariants directly from the exact handlers to their fair-coin counterparts without
duplicating the case analyses, and keeps error-budget arithmetic in `ℕ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose`: `k / 2 ^ κ` statistical closeness
  paired with support inclusion `μ.support ⊆ ν.support`.
* `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.FoprfStateFits`: reachable parameter and
  digest-length invariant for `OPRFState`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose.refl`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose.mono`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose.map`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose.bind`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose.bind_left`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.SubClose.runWith_sample_bind`: closure rules for
  `SubClose`.
* `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.subClose_sampleNonzeroExp`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.subClose_sampleUnitElem_of`: single-draw
  `SubClose` bounds for `PrimeOrderGroupFamily.sampleNonzeroExp` and `sampleUnitElem`
  approximations.
* `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.closeTo_runWith_of_subClose`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.closeTo_runWith_of_lowered_subClose`: lifting a
  per-step `SubClose` bound of budget `c` to `(c * q) / 2 ^ κ` over a `q`-query-bounded or
  `oprfReplyCap`-lowered `q`-query-bounded program.
* `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.foprfOnInput_stateFits`,
  `Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal.foprfOnBackdoor_stateFits`: `FoprfStateFits`
  preservation, `clientCorrupt` preservation, `allowed`-counter growth, and reply-length bounds for
  `foprf`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-- `μ` is within statistical distance `k / 2 ^ κ` of `ν` and satisfies `μ.support ⊆ ν.support`. -/
structure SubClose (κ : ℕ) {α : Type} (μ ν : PMF α) (k : ℕ) : Prop where
  /-- Statistical distance bound `k / 2 ^ κ`. -/
  close : CloseTo μ ν ((k : ℝ≥0) / 2 ^ κ : ℝ≥0)
  /-- Support inclusion into the exact distribution. -/
  support_subset : μ.support ⊆ ν.support

/-- Every distribution is `SubClose` to itself at any budget `k`. -/
theorem SubClose.refl {κ k : ℕ} {α : Type} (μ : PMF α) : SubClose κ μ μ k :=
  ⟨(CloseTo.refl μ).mono zero_le, Set.Subset.rfl⟩

/-- `SubClose` is monotone in the integer draw budget `k`. -/
theorem SubClose.mono {κ k₁ k₂ : ℕ} {α : Type} {μ ν : PMF α}
    (h : SubClose κ μ ν k₁) (hle : k₁ ≤ k₂) : SubClose κ μ ν k₂ :=
  ⟨h.close.mono (ENNReal.coe_le_coe.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) zero_le)), h.support_subset⟩

/-- `SubClose` is preserved by `PMF.map`. -/
theorem SubClose.map {κ k : ℕ} {α β : Type} {μ ν : PMF α}
    (h : SubClose κ μ ν k) (f : α → β) : SubClose κ (μ.map f) (ν.map f) k := by
  refine ⟨h.close.map f, fun _ hb => ?_⟩
  supp_cases hb with ⟨a, ha, rfl⟩
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨a, h.support_subset ha, rfl⟩

/-- `SubClose` composes additively across `PMF.bind`, assuming continuation closeness on
`ν.support`. -/
theorem SubClose.bind {κ k₁ k₂ : ℕ} {α β : Type} {μ ν : PMF α} {f g : α → PMF β}
    (h₁ : SubClose κ μ ν k₁) (h₂ : ∀ a ∈ ν.support, SubClose κ (f a) (g a) k₂) :
    SubClose κ (μ.bind f) (ν.bind g) (k₁ + k₂) := by
  refine ⟨(h₁.close.bind fun a ha => (h₂ a ha).close).mono (le_of_eq ?_), fun b hb => ?_⟩
  · rw [← ENNReal.coe_add, ← add_div, Nat.cast_add]
  · supp_cases hb with ⟨a, ha, hba⟩
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨a, h₁.support_subset ha, (h₂ a (h₁.support_subset ha)).support_subset hba⟩

/-- `SubClose` is preserved under a shared `PMF.bind` continuation. -/
theorem SubClose.bind_left {κ k : ℕ} {α β : Type} {μ ν : PMF α}
    (h : SubClose κ μ ν k) (f : α → PMF β) : SubClose κ (μ.bind f) (ν.bind f) k := by
  simpa only [Nat.add_zero] using h.bind (k₂ := 0) fun a _ => SubClose.refl (f a)

/-- Replace a `ProbOracleComp.sample` step by a `SubClose` mapped sample inside
`ProbOracleComp.runWith` under a shared continuation. -/
theorem SubClose.runWith_sample_bind {κ k : ℕ} {Q S α β γ : Type} {spec : Q → Type}
    (o : (q : Q) → StateT S PMF (spec q)) (s : S)
    {p₁ : ProbComp α} {p₂ : ProbComp β} {g : β → α}
    (h : SubClose κ p₁.eval (p₂.eval.map g) k)
    (f : α → ProbOracleComp spec γ) :
    SubClose κ (ProbOracleComp.runWith o (ProbOracleComp.sample p₁ >>= f) s)
      (ProbOracleComp.runWith o (ProbOracleComp.sample p₂ >>= fun b => f (g b)) s) k := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
    Function.comp_def]
  simpa only [PMF.bind_map, Function.comp_def] using
    h.bind_left (fun a => ProbOracleComp.runWith o (f a) s)

/-- `PrimeOrderGroupFamily.sampleNonzeroExp κ d` is `1 / 2 ^ κ`-`SubClose` to uniform
`(ZMod (F.order d))ˣ` mapped through `fun u => (u : ZMod (F.order d)).val`. -/
theorem subClose_sampleNonzeroExp (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    SubClose κ (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval
      ((ProbComp.uniform (ZMod (F.order d))ˣ).eval.map
        (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val)) 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [ProbComp.eval_uniform]
  have hL : (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval =
      ((F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval.map
        (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val := by
    rw [PMF.map_comp]
    conv_lhs => rw [← PMF.map_id (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval]
    refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
    exact (ZMod.val_natCast_of_lt
      (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr).2).symm
  have hR : (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
      (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val) =
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map ZMod.val := by
    rw [PMF.map_comp]; rfl
  refine ⟨?_, fun r hr => ?_⟩
  · rw [hL, hR, Nat.cast_one]
    exact (F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units κ d).map ZMod.val
  · have hlt := (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr).2
    have hne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp κ d hr
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨Units.mk0 (r : ZMod (F.order d)) hne, by simp, ?_⟩
    simpa only [Units.val_mk0] using ZMod.val_natCast_of_lt hlt

/-- Package a `1 / 2 ^ κ` closeness bound and unit-support witness into `SubClose` against
`sampleUnitElem F d`. -/
theorem subClose_sampleUnitElem_of (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (p : ProbComp (UnitScalar × List Bool))
    (hc : CloseTo p.eval ((sampleUnitElem F d).eval.map (Prod.map UnitScalar.ofUnit id))
      (1 / 2 ^ κ : ℝ≥0))
    (hs : ∀ sc w, (sc, w) ∈ p.eval.support →
      ∃ u : (ZMod (F.order d))ˣ,
        sc = UnitScalar.ofUnit u ∧ w = F.encode d (u • F.generator d)) :
    SubClose κ p.eval ((sampleUnitElem F d).eval.map (Prod.map UnitScalar.ofUnit id)) 1 := by
  refine ⟨by simpa only [Nat.cast_one] using hc, ?_⟩
  rintro ⟨sc, w⟩ h
  obtain ⟨u, rfl, rfl⟩ := hs sc w h
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨(u, F.encode d (u • F.generator d)), ?_, rfl⟩
  simp [sampleUnitElem, ProbComp.eval_uniform]

/-- Lift an invariant-guarded per-step `SubClose` bound of budget `c` to `(c * q) / 2 ^ κ` over a
`q`-query-bounded program, checking invariant preservation only on the exact handler `o₂`. -/
theorem closeTo_runWith_of_subClose {Q S α : Type} {spec : Q → Type} {κ c q : ℕ}
    (o₁ o₂ : (x : Q) → StateT S PMF (spec x)) (inv : S → Prop)
    (hsub : ∀ x s, inv s → SubClose κ (o₁ x s) (o₂ x s) c)
    (hinv : ∀ x s, inv s → ∀ y ∈ (o₂ x s).support, inv y.2)
    {P : ProbOracleComp spec α} (hQ : P.IsQueryBounded q) {s : S} (hs : inv s) :
    CloseTo (ProbOracleComp.runWith o₁ P s) (ProbOracleComp.runWith o₂ P s)
      (((c * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded_of_inv o₁ o₂ inv
    (fun x t ht a t' hy => hinv x t ht (a, t') ((hsub x t ht).support_subset hy))
    (fun x t ht => (hsub x t ht).close) hQ hs).mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_div_assoc', Nat.cast_mul, mul_comm (q : ℝ≥0)]

/-- Lift an invariant-guarded per-step `SubClose` bound of budget `c` and an `OPRFReplyFits`
invariant on `o₂` to `(c * q) / 2 ^ κ` over an `OPRFElemBoundedAt` program whose
`oprfReplyCap`-lowered form is `q`-query-bounded. -/
theorem closeTo_runWith_of_lowered_subClose {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc) {S α : Type} {c q : ℕ}
    (o₁ o₂ : (x : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT S PMF (OPRFExecSpec F x))
    (inv : S → Prop)
    (hsub : ∀ x s, inv s → SubClose κ (o₁ x s) (o₂ x s) c)
    (hfits : ∀ x s, inv s → ∀ y ∈ (o₂ x s).support, OPRFReplyFits F d (outBits κ) x y.1 ∧ inv y.2)
    {P : ProbOracleComp (OPRFExecSpec F) α}
    (hP : OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P)
    (hQ : (P.lowerWith (oprfExecWire F descDecoder)
      (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded q)
    {s : S} (hs : inv s) :
    CloseTo (ProbOracleComp.runWith o₁ P s) (ProbOracleComp.runWith o₂ P s)
      (((c * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  let I := oprfExecWire F descDecoder
  have hfits₁ : ∀ x s, inv s → ∀ y ∈ (o₁ x s).support,
      OPRFReplyFits F d (outBits κ) x y.1 ∧ inv y.2 :=
    fun x s hsi y hy => hfits x s hsi y ((hsub x s hsi).support_subset hy)
  rw [← runWith_lowerWith_eq_of_elemBounded descDecoder outBits elemCap κ d o₁ inv hfits₁ hP s hs,
    ← runWith_lowerWith_eq_of_elemBounded descDecoder outBits elemCap κ d o₂ inv hfits hP s hs]
  refine closeTo_runWith_of_subClose (I.encodeOracle o₁) (I.encodeOracle o₂) inv
    (fun ⟨ch, w⟩ t ht => ?_) (fun ⟨ch, w⟩ t ht y hy => ?_) hQ hs
  · simpa only [WordInterface.encodeOracle_apply] using
      (hsub (I.decodeQuery ch w) t ht).map (fun r => (I.reply (I.decodeQuery ch w) r.1, r.2))
  · rw [WordInterface.encodeOracle_apply, PMF.mem_support_map_iff] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    exact (hfits (I.decodeQuery ch w) t ht r hr).2

/-! ### Reachable parameter and digest-length invariant for `foprf` -/

/-- Reachable parameter and digest-length invariant on `OPRFState Param`: `secParam = κ`,
`param = d`, and every stored `ready` and `table` digest encodes in at most `outBits κ` bits. -/
structure FoprfStateFits {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ) (d : Param)
    (f : OPRFState Param) : Prop where
  /-- Stored security parameter matches `κ`. -/
  secParam : f.secParam = κ
  /-- Stored public parameter matches `d`. -/
  param : f.param = d
  /-- Any ready digest fits in `outBits κ` bits. -/
  ready : ∀ y, f.ready = some y → (encNat y).length ≤ outBits κ
  /-- Every cached table digest fits in `outBits κ` bits. -/
  table : ∀ e ∈ f.table, (encNat e.2).length ≤ outBits κ

private theorem evalTable_stateFits {Param : Type} {outBits : ℕ → ℕ} {κ : ℕ} {d : Param}
    {key : Option (List Bool) × List Bool} {f f' : OPRFState Param} {y : ℕ}
    (hf : FoprfStateFits outBits κ d f)
    (hm : (y, f') ∈ (evalTable outBits key f).eval.support) :
    (encNat y).length ≤ outBits κ ∧ FoprfStateFits outBits κ d f' ∧
      f'.allowed = f.allowed ∧ f'.clientCorrupt = f.clientCorrupt := by
  simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, bind_assoc,
    pure_bind] at hm
  cases hlk : f.table.lookup key with
  | some _ =>
    supp_cases hm [memoize_of_some _ _ _ _ hlk, pure_bind]
    exact ⟨hf.table (key, y) (mem_of_lookup_eq_some hlk), hf, rfl, rfl⟩
  | none =>
    supp_cases hm [memoize_of_none _ _ _ hlk, bind_assoc, pure_bind] with ⟨_, hy₀, rfl, rfl⟩
    have hyl := mem_support_dyadicSample_length outBits κ (hf.secParam ▸ hy₀)
    refine ⟨hyl, ⟨hf.secParam, hf.param, hf.ready, fun e he => ?_⟩, rfl, rfl⟩
    exact (List.mem_cons.mp he).elim (fun h => h ▸ hyl) (hf.table e)

/-- Every supported `foprfOnInput` step preserves `FoprfStateFits` and `clientCorrupt`, increases
`allowed` by at most `1`, and returns only `none`, `some (.params d)` (on `.params`), or a digest
of length at most `outBits κ` (on `.serverEval`, `.poll`, or corrupted-client `.eval`). -/
theorem foprfOnInput_stateFits {Param : Type} {outBits : ℕ → ℕ} {κ : ℕ} {d : Param}
    (i : Fin 2) (x : OPRFInput) {f f' : OPRFState Param} {out : Option (OPRFOutput Param)}
    (hf : FoprfStateFits outBits κ d f)
    (hm : (out, f') ∈ (foprfOnInput outBits i x f).eval.support) :
    FoprfStateFits outBits κ d f' ∧ f'.allowed ≤ f.allowed + 1 ∧
      f'.clientCorrupt = f.clientCorrupt ∧
      (match (generalizing := false) x, out with
        | _, none => True
        | .params, some (.params d') => d' = d
        | .serverEval _, some (.value y) => (encNat y).length ≤ outBits κ
        | .eval _, some (.value y) =>
            i = 1 ∧ f.clientCorrupt = true ∧ (encNat y).length ≤ outBits κ
        | .poll, some (.value y) => (encNat y).length ≤ outBits κ
        | _, _ => False) := by
  by_cases hi : i = 0 <;> simp only [foprfOnInput, hi, ↓reduceIte] at hm
  · cases x with
    | params =>
      supp_cases hm
      exact ⟨hf, Nat.le_succ _, rfl, hf.param⟩
    | allow =>
      supp_cases hm
      exact ⟨⟨hf.secParam, hf.param, hf.ready, hf.table⟩, le_rfl, rfl, trivial⟩
    | serverEval _ =>
      supp_cases hm with ⟨⟨_, _⟩, ht, rfl, rfl⟩
      obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits hf ht
      exact ⟨hf₁, ha ▸ Nat.le_succ _, hc, hy⟩
    | eval _ | poll =>
      supp_cases hm
      exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
  · cases x with
    | params =>
      supp_cases hm
      exact ⟨hf, Nat.le_succ _, rfl, hf.param⟩
    | eval _ =>
      split_ifs at hm with hcc
      · supp_cases hm with ⟨⟨_, _⟩, ht, rfl, rfl⟩
        obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits
          (f := { f with used := f.used + 1 }) ⟨hf.secParam, hf.param, hf.ready, hf.table⟩ ht
        exact ⟨hf₁, ha ▸ Nat.le_succ _, hc, by omega, hcc, hy⟩
      · supp_cases hm
        exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
      · cases hp : f.pending <;> simp only [hp] at hm <;> supp_cases hm
        · exact ⟨⟨hf.secParam, hf.param, nofun, hf.table⟩, Nat.le_succ _, rfl, trivial⟩
        · exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
    | poll =>
      supp_cases hm
      refine ⟨hf, Nat.le_succ _, rfl, ?_⟩
      cases hr : f'.ready with
      | none => trivial
      | some y => exact hf.ready y hr
    | serverEval _ | allow =>
      supp_cases hm
      exact ⟨hf, Nat.le_succ _, rfl, trivial⟩

/-- Every supported `foprfOnBackdoor` step preserves `FoprfStateFits`, `allowed`, and
`clientCorrupt`, and returns either `f'.toStatus` or an optional digest of length at most
`outBits κ`. -/
theorem foprfOnBackdoor_stateFits {Param : Type} {outBits : ℕ → ℕ} {κ : ℕ} {d : Param}
    (q : OPRFBackQ) {f f' : OPRFState Param} {out : OPRFBackR Param}
    (hf : FoprfStateFits outBits κ d f)
    (hm : (out, f') ∈ (foprfOnBackdoor outBits q f).eval.support) :
    FoprfStateFits outBits κ d f' ∧ f'.allowed = f.allowed ∧
      f'.clientCorrupt = f.clientCorrupt ∧
      (match (generalizing := false) out with
        | .status st => st = f'.toStatus
        | .evalResult none => True
        | .evalResult (some y) => (encNat y).length ≤ outBits κ) := by
  have hdel : ∀ (key : Option (List Bool) × List Bool) (u : ℕ),
      (out, f') ∈ (do
        let (y, s') ← evalTable outBits key { f with pending := none, used := u }
        let s₂ := { s' with ready := some y }
        return (OPRFBackR.status s₂.toStatus, s₂)).eval.support →
      FoprfStateFits outBits κ d f' ∧ f'.allowed = f.allowed ∧
        f'.clientCorrupt = f.clientCorrupt ∧ out = .status f'.toStatus := by
    intro key u h
    supp_cases h with ⟨⟨_, _⟩, ht, rfl, rfl⟩
    obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits
      (f := { f with pending := none, used := u }) ⟨hf.secParam, hf.param, hf.ready, hf.table⟩ ht
    exact ⟨⟨hf₁.secParam, hf₁.param, fun _ h => Option.some.inj h ▸ hy, hf₁.table⟩, ha, hc, rfl⟩
  cases q with
  | status =>
    supp_cases hm [foprfOnBackdoor]
    exact ⟨hf, rfl, rfl, rfl⟩
  | deliver _ =>
    dsimp only [foprfOnBackdoor] at hm
    cases hp : f.pending <;> simp only [hp] at hm
    · supp_cases hm
      exact ⟨hf, rfl, rfl, rfl⟩
    · split_ifs at hm
      · obtain ⟨hf', ha, hc, rfl⟩ := hdel _ f.used hm
        exact ⟨hf', ha, hc, rfl⟩
      · obtain ⟨hf', ha, hc, rfl⟩ := hdel _ (f.used + 1) hm
        exact ⟨hf', ha, hc, rfl⟩
      · supp_cases hm
        exact ⟨hf, rfl, rfl, rfl⟩
  | offlineEval _ _ =>
    dsimp only [foprfOnBackdoor] at hm
    split_ifs at hm
    · supp_cases hm with ⟨⟨_, _⟩, ht, rfl, rfl⟩
      obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits hf ht
      exact ⟨hf₁, ha, hc, hy⟩
    · supp_cases hm
      exact ⟨hf, rfl, rfl, trivial⟩

end Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal

end
