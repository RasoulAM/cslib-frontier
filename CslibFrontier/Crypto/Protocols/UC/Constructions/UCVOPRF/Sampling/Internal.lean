/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Internal
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.WordPorts
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.SuppCases

/-!
# Internal Sampling-Bridge Helpers for Verifiable `2HashDH` UC VOPRF

Shared `SubClose` helpers and reachable `fvoprf` state invariants used by
`UCVOPRF.Sampling.Protocol` and `UCVOPRF.Sampling.Simulator` (part of `#8377`, `#11047`, `#10521`,
and `#17987`). Imported privately by those two submodules and not re-exported by
`UCVOPRF.Sampling`.

The `SubClose` predicate, its monadic closure rules, `subClose_sampleNonzeroExp`,
`subClose_sampleUnitElem_of`, and `closeTo_runWith_of_subClose` are reused directly from
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Internal`, and
`sampleUnitElemSampled` is reused directly from
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Protocol`. This module adds only
the `sampleExp` and `sampleUnitElemSampled` `SubClose` bounds, the `voprfReplyCap`-lowered
`runWith` lift, and the `fvoprf` state-fit invariant `FvoprfStateFits` (parameterized by a
committed-key predicate `keyOk` so both element-validity and length-bound callers share it).

All declarations are original formalizations for this library.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal.FvoprfStateFits`: reachable parameter,
  committed-key, and digest-length invariant for `VOPRFState`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal.subClose_sampleExp`,
  `Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal.subClose_sampleUnitElemSampled`: single-draw
  `SubClose` bounds for `PrimeOrderGroupFamily.sampleExp` and `OPRF.sampleUnitElemSampled`.
* `Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal.closeTo_runWith_of_voprfLowered_subClose`:
  lifting a per-step `SubClose` bound of budget `c` to `(c * q) / 2 ^ κ` over a
  `VOPRFElemBoundedAt` program whose `voprfReplyCap`-lowered form is `q`-query-bounded.
* `Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal.fvoprfOnInput_stateFits`,
  `Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal.fvoprfOnBackdoor_stateFits`: `FvoprfStateFits`
  preservation, `clientCorrupt` preservation, `allowed`-counter growth, and reply bounds for
  `fvoprf`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal
open scoped NNReal

/-- `PrimeOrderGroupFamily.sampleExp κ d` is `1 / 2 ^ κ`-`SubClose` to uniform `ZMod (F.order d)`
mapped through `ZMod.val`. -/
theorem subClose_sampleExp (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    SubClose κ (F.toPrimeOrderGroupFamily.sampleExp κ d).eval
      ((ProbComp.uniform (ZMod (F.order d))).eval.map ZMod.val) 1 := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [ProbComp.eval_uniform]
  have hL : (F.toPrimeOrderGroupFamily.sampleExp κ d).eval =
      ((F.toPrimeOrderGroupFamily.sampleExp κ d).eval.map
        (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val := by
    rw [PMF.map_comp]
    conv_lhs => rw [← PMF.map_id (F.toPrimeOrderGroupFamily.sampleExp κ d).eval]
    refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
    exact (ZMod.val_natCast_of_lt
      (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hr)).symm
  refine ⟨?_, fun r hr => ?_⟩
  · rw [hL, Nat.cast_one]
    exact (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ d).symm.map ZMod.val
  · have hlt := F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hr
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨(r : ZMod (F.order d)), by simp, ZMod.val_natCast_of_lt hlt⟩

/-- `OPRF.sampleUnitElemSampled F κ d` is `1 / 2 ^ κ`-`SubClose` to `OPRF.sampleUnitElem F d`
mapped through `Prod.map UnitScalar.ofUnit id`. -/
theorem subClose_sampleUnitElemSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    SubClose κ (sampleUnitElemSampled F κ d).eval
      ((sampleUnitElem F d).eval.map (Prod.map UnitScalar.ofUnit id)) 1 :=
  subClose_sampleUnitElem_of F κ d _ (closeTo_sampleUnitElemSampled F κ d)
    (fun _ _ h => mem_support_sampleUnitElemSampled F κ d h)

/-- Lift an invariant-guarded per-step `SubClose` bound of budget `c` and a `VOPRFReplyFits`
invariant on `o₂` to `(c * q) / 2 ^ κ` over a `VOPRFElemBoundedAt` program whose
`voprfReplyCap`-lowered form is `q`-query-bounded. -/
theorem closeTo_runWith_of_voprfLowered_subClose {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc) {S α : Type} {c q : ℕ}
    (o₁ o₂ : (x : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT S PMF (VOPRFExecSpec F x))
    (inv : S → Prop)
    (hsub : ∀ x s, inv s → SubClose κ (o₁ x s) (o₂ x s) c)
    (hfits : ∀ x s, inv s → ∀ y ∈ (o₂ x s).support,
      VOPRFReplyFits F d (outBits κ) x y.1 ∧ inv y.2)
    {P : ProbOracleComp (VOPRFExecSpec F) α}
    (hP : VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P)
    (hQ : (P.lowerWith (voprfExecWire F descDecoder)
      (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q)
    {s : S} (hs : inv s) :
    CloseTo (ProbOracleComp.runWith o₁ P s) (ProbOracleComp.runWith o₂ P s)
      (((c * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  rw [← runWith_voprfWindowProg_eq_of_elemBounded descDecoder outBits elemCap κ d o₁ inv
      (fun x t ht y hy => hfits x t ht y ((hsub x t ht).support_subset hy)) hP s hs,
    ← runWith_voprfWindowProg_eq_of_elemBounded descDecoder outBits elemCap κ d o₂ inv
      hfits hP s hs]
  exact closeTo_runWith_of_subClose o₁ o₂ inv hsub
    (fun x t ht y hy => (hfits x t ht y hy).2)
    (isQueryBounded_voprfWindowProg_of_lowerWith descDecoder _ hQ) hs

/-! ### Reachable parameter, committed-key, and digest-length invariant for `fvoprf` -/

/-- Reachable parameter, committed-key, and digest-length invariant on `VOPRFState Param Key`:
`secParam = κ`, `param = d`, any `committedKey` satisfies `keyOk`, and every stored `ready` and
`table` digest encodes in at most `outBits κ` bits. -/
structure FvoprfStateFits {Param Key : Type} (outBits : ℕ → ℕ) (κ : ℕ) (d : Param)
    (keyOk : Key → Prop) (f : VOPRFState Param Key) : Prop where
  /-- Stored security parameter matches `κ`. -/
  secParam : f.secParam = κ
  /-- Stored public parameter matches `d`. -/
  param : f.param = d
  /-- Any committed server public key satisfies `keyOk`. -/
  committedKey : ∀ pk, f.committedKey = some pk → keyOk pk
  /-- Any ready delivered digest fits in `outBits κ` bits. -/
  ready : ∀ ev, f.ready = some ev → (encNat ev.value).length ≤ outBits κ
  /-- Every cached table digest fits in `outBits κ` bits. -/
  table : ∀ e ∈ f.table, (encNat e.2).length ≤ outBits κ

private theorem evalTable_stateFits {Param Key : Type} [DecidableEq Key] {outBits : ℕ → ℕ}
    {κ : ℕ} {d : Param} {keyOk : Key → Prop} {key : Option Key × List Bool}
    {f f' : VOPRFState Param Key} {y : ℕ}
    (hf : FvoprfStateFits outBits κ d keyOk f)
    (hm : (y, f') ∈ (VOPRF.evalTable outBits key f).eval.support) :
    (encNat y).length ≤ outBits κ ∧ FvoprfStateFits outBits κ d keyOk f' ∧
      f'.allowed = f.allowed ∧ f'.clientCorrupt = f.clientCorrupt := by
  simp only [VOPRF.evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, bind_assoc,
    pure_bind] at hm
  cases hlk : f.table.lookup key with
  | some _ =>
    supp_cases hm [memoize_of_some _ _ _ _ hlk, pure_bind]
    exact ⟨hf.table (key, y) (mem_of_lookup_eq_some hlk), hf, rfl, rfl⟩
  | none =>
    supp_cases hm [memoize_of_none _ _ _ hlk, bind_assoc, pure_bind] with ⟨_, hy₀, rfl, rfl⟩
    have hyl := mem_support_dyadicSample_length outBits κ (hf.secParam ▸ hy₀)
    refine ⟨hyl, { hf with table := fun e he => ?_ }, rfl, rfl⟩
    exact (List.mem_cons.mp he).elim (fun h => h ▸ hyl) (hf.table e)

/-- Every supported `fvoprfOnInput` step preserves `FvoprfStateFits` and `clientCorrupt`, increases
`allowed` by at most `1`, and returns only `none`, `some (.params d pk)` with `keyOk pk` (on
`.params`), or a digest of length at most `outBits κ` (on `.serverEval`, `.poll`, or
corrupted-client `.eval`). -/
theorem fvoprfOnInput_stateFits {Param Key : Type} [DecidableEq Key] {outBits : ℕ → ℕ}
    {κ : ℕ} {d : Param} {keyOk : Key → Prop} (i : Fin 2) (x : VOPRFInput)
    {f f' : VOPRFState Param Key} {out : Option (VOPRFOutput Param Key)}
    (hf : FvoprfStateFits outBits κ d keyOk f)
    (hm : (out, f') ∈ (fvoprfOnInput outBits i x f).eval.support) :
    FvoprfStateFits outBits κ d keyOk f' ∧ f'.allowed ≤ f.allowed + 1 ∧
      f'.clientCorrupt = f.clientCorrupt ∧
      (match (generalizing := false) x, out with
        | _, none => True
        | .params, some (.params d' pk) => d' = d ∧ keyOk pk
        | .serverEval _, some (.value y) => (encNat y).length ≤ outBits κ
        | .eval _, some (.value y) =>
            i = 1 ∧ f.clientCorrupt = true ∧ (encNat y).length ≤ outBits κ
        | .poll, some (.value y) => (encNat y).length ≤ outBits κ
        | _, _ => False) := by
  cases x with
  | params =>
    simp only [fvoprfOnInput, ite_self] at hm
    supp_cases hm
    refine ⟨hf, Nat.le_succ _, rfl, ?_⟩
    cases hck : f'.committedKey with
    | none => trivial
    | some pk => exact ⟨hf.param, hf.committedKey pk hck⟩
  | allow =>
    by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte] at hm <;> supp_cases hm
    · exact ⟨{ hf with }, le_rfl, rfl, trivial⟩
    · exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
  | serverEval _ =>
    by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte] at hm
    · supp_cases hm with ⟨⟨_, _⟩, ht, rfl, rfl⟩
      obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits hf ht
      exact ⟨hf₁, ha ▸ Nat.le_succ _, hc, hy⟩
    · supp_cases hm
      exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
  | eval _ =>
    by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte] at hm
    · supp_cases hm
      exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
    · split_ifs at hm with hcc
      · supp_cases hm with ⟨⟨_, _⟩, ht, rfl, rfl⟩
        obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits (f := { f with used := f.used + 1 })
          { hf with } ht
        exact ⟨hf₁, ha ▸ Nat.le_succ _, hc, by omega, hcc, hy⟩
      · supp_cases hm
        exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
      · cases hp : f.pending <;> simp only [hp] at hm <;> supp_cases hm
        · exact ⟨{ hf with ready := nofun }, Nat.le_succ _, rfl, trivial⟩
        · exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
  | poll =>
    by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte] at hm <;> supp_cases hm
    · exact ⟨hf, Nat.le_succ _, rfl, trivial⟩
    · refine ⟨hf, Nat.le_succ _, rfl, ?_⟩
      cases hr : f'.ready with
      | none => trivial
      | some ev => exact hf.ready ev hr

/-- Every supported `fvoprfOnBackdoor` step preserves `FvoprfStateFits` (assuming `keyOk pk` when
registering a fresh `pk` on `f.committedKey = none`), `allowed`, and `clientCorrupt`, and returns
either `f'.toStatus` or an optional digest of length at most `outBits κ`. -/
theorem fvoprfOnBackdoor_stateFits {Param Key : Type} [DecidableEq Key] {outBits : ℕ → ℕ}
    {κ : ℕ} {d : Param} {keyOk : Key → Prop} (q : VOPRFBackQ Key)
    {f f' : VOPRFState Param Key} {out : VOPRFBackR Param Key}
    (hf : FvoprfStateFits outBits κ d keyOk f)
    (hreg : ∀ pk, q = .registerKey pk → f.committedKey = none → keyOk pk)
    (hm : (out, f') ∈ (fvoprfOnBackdoor outBits q f).eval.support) :
    FvoprfStateFits outBits κ d keyOk f' ∧ f'.allowed = f.allowed ∧
      f'.clientCorrupt = f.clientCorrupt ∧
      (match (generalizing := false) out with
        | .status st => st = f'.toStatus
        | .evalResult none => True
        | .evalResult (some y) => (encNat y).length ≤ outBits κ) := by
  have hdel : ∀ (key : Option Key × List Bool) (inp : List Bool) (u : ℕ),
      (out, f') ∈ (do
        let (y, s') ← VOPRF.evalTable outBits key { f with pending := none, used := u }
        let s₂ := { s' with ready := some { input := inp, value := y } }
        return (VOPRFBackR.status s₂.toStatus, s₂)).eval.support →
      FvoprfStateFits outBits κ d keyOk f' ∧ f'.allowed = f.allowed ∧
        f'.clientCorrupt = f.clientCorrupt ∧ out = .status f'.toStatus := fun key inp u h => by
    supp_cases h with ⟨⟨_, _⟩, ht, rfl, rfl⟩
    obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits
      (f := { f with pending := none, used := u }) { hf with } ht
    exact ⟨{ hf₁ with ready := fun _ hr => Option.some.inj hr ▸ hy }, ha, hc, rfl⟩
  cases q with
  | status =>
    supp_cases hm [fvoprfOnBackdoor]
    exact ⟨hf, rfl, rfl, rfl⟩
  | registerKey pk =>
    dsimp only [fvoprfOnBackdoor] at hm
    split_ifs at hm with hnone <;> supp_cases hm
    · have hok := hreg pk rfl (Option.isNone_iff_eq_none.mp hnone)
      exact ⟨{ hf with committedKey := fun _ h => Option.some.inj h ▸ hok }, rfl, rfl, rfl⟩
    · exact ⟨hf, rfl, rfl, rfl⟩
  | deliver =>
    dsimp only [fvoprfOnBackdoor] at hm
    cases hp : f.pending <;> cases hck : f.committedKey <;> simp only [hp, hck] at hm
    · supp_cases hm
      exact ⟨hf, rfl, rfl, rfl⟩
    · supp_cases hm
      exact ⟨hf, rfl, rfl, rfl⟩
    · supp_cases hm
      exact ⟨hf, rfl, rfl, rfl⟩
    · simp only [hck] at hdel
      split_ifs at hm
      · obtain ⟨hf', ha, hc, rfl⟩ := hdel _ _ f.used hm
        exact ⟨hf', ha, hc, rfl⟩
      · obtain ⟨hf', ha, hc, rfl⟩ := hdel _ _ (f.used + 1) hm
        exact ⟨hf', ha, hc, rfl⟩
      · supp_cases hm
        exact ⟨hf, rfl, rfl, rfl⟩
  | offlineEval _ _ =>
    dsimp only [fvoprfOnBackdoor] at hm
    split_ifs at hm
    · supp_cases hm with ⟨⟨_, _⟩, ht, rfl, rfl⟩
      obtain ⟨hy, hf₁, ha, hc⟩ := evalTable_stateFits hf ht
      exact ⟨hf₁, ha, hc, hy⟩
    · supp_cases hm
      exact ⟨hf, rfl, rfl, trivial⟩

end Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal

end
