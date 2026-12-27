/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Crypto.Game.FailureEvent
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-permutation collision resistance of the sponge construction

This module establishes ideal-permutation collision-resistance bounds for the sponge construction of
`CslibFrontier/Crypto/Primitives/Hash/Sponge.lean` (after [BertoniDaemenPeetersVanAssche2008] and
[KatzLindell2020], Section 7.3.3, Construction 7.6) against **randomized adaptive adversaries**
(`ProbOracleComp (PermOracleSpec ...)`) making both forward (`P`) and inverse (`P⁻¹`) queries to a
uniformly random permutation `π : Equiv.Perm (R × C)`.

## Scope and deviations

* **Citation status (step toward `#5293`)**: the bounds formalize the security analysis after
  [KatzLindell2020], Section 7.3.3, proving the `2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 / 2 ^ v`
  concrete bound (`succProbability_spongeHashCollisionExp_prefixBits_le`) and asymptotic
  `Negligible` guarantees (`negligible_spongeHashCollisionExp_prefixBits`), while leaving an
  independent primary-source locator audit and `register_result` entry open under `#5293`.
* **Randomized adaptive adversary class**: adversaries run as `ProbOracleComp (PermOracleSpec ...)`
  with private finite uniform coins (`ProbOracleComp.sample`) and bidirectional oracle queries
  (`ProbOracleComp.query`), reduced to deterministic programs per coin choice via
  `ProbOracleComp.coinLaw` and `ProbOracleComp.fixCoins`.
* **Query-complete budget and `< 2×` constant**: the budget `Q` bounds `withAbsorbEval A` /
  `withHashAbsorbEval r c A` (`A`'s oracle queries together with forward queries absorbing both
  output messages), and the unconditional capacity bound carries constant `2 * Q ^ 2 / 2 ^ c`
  (within factor `2` of `q * (q + 1) / 2 ^ c` in `[KatzLindell2020]`, Section 7.3.3). All bounds
  are information-theoretic in the ideal-permutation model (zero computational hardness
  assumptions).

## Main definitions

* `Cslib.Crypto.Sponge.withAbsorbEval`, `Cslib.Crypto.Sponge.withHashAbsorbEval`:
  post-evaluating oracle wrappers on `ProbOracleComp` for block sequences and padded bit strings.
* `Cslib.Crypto.Sponge.spongeBlockCollisionExp`, `Cslib.Crypto.Sponge.spongeHashCollisionExp`:
  adaptive bidirectional ideal-permutation collision games on block sequences and bit-string
  messages against randomized `ProbOracleComp` adversaries.
* `Cslib.Crypto.Sponge.prefixBits`: `v`-bit output projection of an `(r + c)`-bit sponge state
  (after [KatzLindell2020], Section 7.3.3, Construction 7.6).

## Main results

* `Cslib.Crypto.Sponge.isQueryBounded_withAbsorbEval_of_length_le`,
  `Cslib.Crypto.Sponge.isQueryBounded_withHashAbsorbEval_of_length_le`: support-restricted
  query-budget transfer laws for post-evaluated block and padded bit-string collision finders.
* `Cslib.Crypto.Sponge.card_filter_prefixBits`: exact preimage fiber cardinality `2 ^ (r + c - v)`
  for `prefixBits`.
* `Cslib.Crypto.Sponge.succProbability_spongeBlockCollisionExp_le_exact`,
  `Cslib.Crypto.Sponge.succProbability_spongeBlockCollisionExp_le`: exact without-replacement and
  unconditional ideal-permutation collision bounds for block-level sponges over finite `(R, C, O)`.
* `Cslib.Crypto.Sponge.succProbability_spongeHashCollisionExp_le`,
  `Cslib.Crypto.Sponge.succProbability_spongeHashCollisionExp_prefixBits_le`: collision-resistance
  bounds for padded bit-string sponge hashing with `v`-bit prefix outputs (after [KatzLindell2020],
  Section 7.3.3).
* `Cslib.Crypto.Sponge.negligible_spongeHashCollisionExp_prefixBits`: asymptotic `Negligible`
  collision probability for polynomially query-bounded randomized adaptive adversaries.

## Implementation notes

* **Direction-tagged lazy history**: `histAnswer` refines `RandomPermutation.answer` by prepending
  direction-tagged entries `HistEntry` (`isFwd : Bool`) so forward and inverse queries check their
  respective bad events (`stepBad`, `isGoodHist`) while keeping `Hist.toCache` identical to the
  underlying permutation cache.
* **Post-evaluation and coin fixing**: `withAbsorbEval` appends forward absorption queries for both
  output messages without changing the permutation-world output distribution, ensuring every
  evaluated `IsInput` lies in the recorded history. `ProbOracleComp.coinLaw` and
  `ProbOracleComp.fixCoins` reduce randomized adversaries to deterministic oracle programs per coin
  tape.
* **Named predicates**: multi-field invariants (`HistStepInv`, `FwdStepSafe`, `InvStepSafe`, and
  `FwdTrace`) are modeled as private `Prop`-valued structures rather than nested conjunctions.

## References

* [G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 7.3.3 (Construction 7.6).
-/

public section

namespace Cslib.Crypto.Sponge

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open scoped ENNReal NNReal BigOperators

/-! ### Direction-tagged bidirectional permutation history -/

private structure HistEntry (R C : Type) where
  isFwd : Bool
  input : R × C
  output : R × C
  deriving DecidableEq

private abbrev Hist (R C : Type) := List (HistEntry R C)

private def Hist.toCache {R C : Type} (h : Hist R C) : Cache (R × C) :=
  h.map fun e => (e.input, e.output)

private lemma Hist.length_toCache {R C : Type} (h : Hist R C) :
    (Hist.toCache h).length = h.length :=
  List.length_map _

private def stepBad {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) (h : Hist R C) (e : HistEntry R C) : Bool :=
  if e.isFwd then
    decide (e.output.2 = 0) ||
      h.any fun prev =>
        decide (e.output.2 = prev.output.2) ||
        decide (e.output.2 = prev.input.2) ||
        decide (out e.output = out prev.output)
  else
    decide (e.input.2 = 0) ||
      h.any fun prev => decide (e.input.2 = prev.output.2)

private def isGoodHist {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) : Hist R C → Bool
  | [] => true
  | e :: h => !stepBad out h e && isGoodHist out h

@[simp] private lemma isGoodHist_cons {R C O : Type} [Zero C] [DecidableEq C] [DecidableEq O]
    (out : R × C → O) (e : HistEntry R C) (h : Hist R C) :
    isGoodHist out (e :: h) = (!stepBad out h e && isGoodHist out h) := rfl

/-! ### Exact lazy bidirectional handler recording query direction -/

section LazyHist

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Nonempty R] [Nonempty C]

private noncomputable def histAnswer (q : PermQuery (R × C)) :
    StateT (Hist R C) PMF (R × C) := fun h =>
  match q with
  | .forward x =>
    match (Hist.toCache h).lookup x with
    | some y => PMF.pure (y, h)
    | none =>
      if hne : (unusedRange (Hist.toCache h)).Nonempty then
        (PMF.uniformOfFinset (unusedRange (Hist.toCache h)) hne).map fun y =>
          (y, ⟨true, x, y⟩ :: h)
      else
        (PMF.uniformOfFintype (R × C)).map fun y => (y, ⟨true, x, y⟩ :: h)
  | .inverse y =>
    match invLookup (Hist.toCache h) y with
    | some x => PMF.pure (x, h)
    | none =>
      if hne : (unusedDomain (Hist.toCache h)).Nonempty then
        (PMF.uniformOfFinset (unusedDomain (Hist.toCache h)) hne).map fun x =>
          (x, ⟨false, x, y⟩ :: h)
      else
        (PMF.uniformOfFintype (R × C)).map fun x => (x, ⟨false, x, y⟩ :: h)

private lemma map_histAnswer_eq_answer (q : PermQuery (R × C)) (h : Hist R C) :
    (histAnswer q h).map (fun p => (p.1, Hist.toCache p.2)) =
      RandomPermutation.answer q (Hist.toCache h) := by
  cases q with
  | forward x =>
    cases hq : (Hist.toCache h).lookup x with
    | some y =>
      simp [histAnswer, hq, RandomPermutation.answer_forward_of_some hq]
    | none =>
      rw [RandomPermutation.answer_forward_of_none hq]
      simp only [histAnswer, hq]
      split_ifs <;> simp [PMF.map_comp, Function.comp_def, Hist.toCache]
  | inverse y =>
    cases hq : invLookup (Hist.toCache h) y with
    | some x =>
      simp [histAnswer, hq, RandomPermutation.answer_inverse_of_some hq]
    | none =>
      rw [RandomPermutation.answer_inverse_of_none hq]
      simp only [histAnswer, hq]
      split_ifs <;> simp [PMF.map_comp, Function.comp_def, Hist.toCache]

private lemma run_interpret_histAnswer_complete {β : Type}
    (program : OracleComp (PermOracleSpec (R × C)) β) :
    ((OracleComp.interpret histAnswer program).run []).bind
      (fun (result, h') => (complete (Hist.toCache h')).map (result, ·)) =
    (PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program).map (·, π) := by
  have hsim := OracleComp.run_interpret_map_state histAnswer RandomPermutation.answer Hist.toCache
    map_histAnswer_eq_answer program ([] : Hist R C)
  have hnil : Hist.toCache ([] : Hist R C) = [] := rfl
  simp only [hnil] at hsim
  have hcomp := run_interpret_answer_complete program ([] : Cache (R × C)) isPartialBijection_nil
  simp only [complete_nil, PMF.monad_bind_eq_bind] at hcomp
  rw [← hcomp, ← hsim, PMF.bind_map]
  rfl

/-- Single-step invariant preserved by `histAnswer`: the cache remains a partial bijection, grows by
at most one entry, and retains all previously recorded pairs. -/
private structure HistStepInv {R C : Type} (h h' : Hist R C) : Prop where
  isPartialBijection : IsPartialBijection (Hist.toCache h')
  length_le : h'.length ≤ h.length + 1
  subset : ∀ e ∈ Hist.toCache h, e ∈ Hist.toCache h'

private lemma mem_support_histAnswer_inv (q : PermQuery (R × C)) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    {a : R × C} {h' : Hist R C} (hmem : (a, h') ∈ (histAnswer q h).support) :
    HistStepInv h h' := by
  cases q with
  | forward x =>
    simp only [histAnswer] at hmem
    cases hx : (Hist.toCache h).lookup x with
    | some y =>
      rw [hx] at hmem
      supp_cases hmem
      exact ⟨hb, Nat.le_succ _, fun _ he => he⟩
    | none =>
      have hne := hb.unusedRange_nonempty hx
      simp only [hx, hne, ↓reduceDIte] at hmem
      supp_cases hmem [PMF.mem_support_uniformOfFinset_iff]
      rename_i y hy
      exact ⟨hb.cons_of_lookup_eq_none hx (mem_unusedRange_iff.mp hy), le_rfl,
        fun _ he => List.mem_cons_of_mem _ he⟩
  | inverse y =>
    simp only [histAnswer] at hmem
    cases hy : invLookup (Hist.toCache h) y with
    | some x =>
      rw [hy] at hmem
      supp_cases hmem
      exact ⟨hb, Nat.le_succ _, fun _ he => he⟩
    | none =>
      have hne := hb.unusedDomain_nonempty hy
      simp only [hy, hne, ↓reduceDIte] at hmem
      supp_cases hmem [PMF.mem_support_uniformOfFinset_iff]
      rename_i x hx
      exact ⟨hb.cons_of_lookup_eq_none (mem_unusedDomain_iff.mp hx) hy, le_rfl,
        fun _ he => List.mem_cons_of_mem _ he⟩

private lemma run_interpret_histAnswer_inv {β : Type}
    (program : OracleComp (PermOracleSpec (R × C)) β) (h₀ h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    (hsub₀ : ∀ e ∈ Hist.toCache h₀, e ∈ Hist.toCache h)
    {res : β} {h' : Hist R C}
    (hmem : (res, h') ∈ ((OracleComp.interpret histAnswer program).run h).support) :
    IsPartialBijection (Hist.toCache h') ∧
      (∀ e ∈ Hist.toCache h₀, e ∈ Hist.toCache h') := by
  refine OracleComp.run_interpret_invariant histAnswer
    (fun s => IsPartialBijection (Hist.toCache s) ∧ ∀ e ∈ Hist.toCache h₀, e ∈ Hist.toCache s)
    (fun q s hs a s' hstep => ?_) program h ⟨hb, hsub₀⟩ res h' hmem
  have hinv := mem_support_histAnswer_inv q s hs.1 hstep
  exact ⟨hinv.isPartialBijection, fun e he => hinv.subset e (hs.2 e he)⟩

private lemma histAnswer_forward_mem_cache (x : R × C) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h))
    {y : R × C} {h' : Hist R C} (hmem : (y, h') ∈ (histAnswer (.forward x) h).support) :
    (x, y) ∈ Hist.toCache h' := by
  simp only [histAnswer] at hmem
  cases hx : (Hist.toCache h).lookup x with
  | some y₀ =>
    rw [hx] at hmem
    supp_cases hmem
    exact mem_of_lookup_eq_some hx
  | none =>
    have hne := hb.unusedRange_nonempty hx
    simp only [hx, hne, ↓reduceDIte] at hmem
    supp_cases hmem [PMF.mem_support_uniformOfFinset_iff]
    exact List.mem_cons_self

end LazyHist

/-! ### Oracle-level sponge absorption and post-evaluating wrapper -/

section AbsorbOracle

variable {R C : Type} [AddGroup R]

private def absorbQueryFrom (y : R × C) :
    List R → ProbOracleComp (PermOracleSpec (R × C)) (R × C)
  | [] => pure y
  | m :: ms => do
    let y' ← ProbOracleComp.query (spec := PermOracleSpec (R × C)) (.forward (y.1 + m, y.2))
    absorbQueryFrom y' ms

private lemma isQueryBounded_absorbQueryFrom (y : R × C) (ms : List R) :
    (absorbQueryFrom y ms).IsQueryBounded ms.length := by
  induction ms generalizing y with
  | nil => exact IsCostBounded.pure y 0
  | cons m ms ih =>
    change IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (ProbOracleComp.query (spec := PermOracleSpec (R × C)) (.forward (y.1 + m, y.2)) >>=
        fun y' => absorbQueryFrom y' ms) (ms.length + 1)
    exact ProbOracleComp.isCostBounded_query_bind ih

private lemma interpret_evalPerm_absorbQueryFrom (π : Equiv.Perm (R × C)) (y : R × C)
    (ms : List R) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
        (absorbQueryFrom y ms) =
      PMF.pure (ms.foldl (absorbStep π) y) := by
  induction ms generalizing y with
  | nil => simp [absorbQueryFrom]
  | cons m ms ih =>
    change (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
        (ProbOracleComp.query (.forward (y.1 + m, y.2)) >>= fun y' =>
          absorbQueryFrom y' ms)) = _
    rw [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
      Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, ih]
    rfl

variable [Zero C]

/-- Evaluate `absorb P ms` using forward queries to `PermOracleSpec (R × C)` inside
`ProbOracleComp`. -/
private def absorbQuery (ms : List R) : ProbOracleComp (PermOracleSpec (R × C)) (R × C) :=
  absorbQueryFrom 0 ms

/-- Run a randomized block-collision adversary `A` and then evaluate `absorb` on both output block
sequences via forward queries, returning the original pair `(ms₁, ms₂)`. -/
def withAbsorbEval (A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)) :
    ProbOracleComp (PermOracleSpec (R × C)) (List R × List R) := do
  let (ms₁, ms₂) ← A
  let _ ← absorbQuery ms₁
  let _ ← absorbQuery ms₂
  return (ms₁, ms₂)

/-- `absorbQuery ms` makes at most `ms.length` external permutation queries. -/
private lemma isQueryBounded_absorbQuery (ms : List R) :
    (absorbQuery (C := C) ms).IsQueryBounded ms.length :=
  isQueryBounded_absorbQueryFrom (C := C) 0 ms

/-- If `A` makes at most `qA` external queries and every output pair `(ms₁, ms₂) ∈ A.support` has
total block length `ms₁.length + ms₂.length ≤ L`, then `withAbsorbEval A` makes at most `qA + L`
external queries. -/
theorem isQueryBounded_withAbsorbEval_of_length_le
    {A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)} {qA L : ℕ}
    (hA : A.IsQueryBounded qA)
    (hL : ∀ ms₁ ms₂ : List R, (ms₁, ms₂) ∈ A.support → ms₁.length + ms₂.length ≤ L) :
    (withAbsorbEval A).IsQueryBounded (qA + L) := by
  unfold withAbsorbEval
  refine hA.bind_on_support fun ⟨ms₁, ms₂⟩ hsupp => ?_
  have h1 := isQueryBounded_absorbQuery (C := C) ms₁
  have h2 := isQueryBounded_absorbQuery (C := C) ms₂
  exact (h1.bind fun _ => h2.bind_pure).mono (hL ms₁ ms₂ hsupp)

private lemma interpret_evalPerm_withAbsorbEval (π : Equiv.Perm (R × C))
    (A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
        (withAbsorbEval A) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A := by
  unfold withAbsorbEval absorbQuery
  rw [OracleComp.interpret_bind, Probability.PMF.monad_bind_eq_bind]
  conv_rhs => rw [← PMF.bind_pure (OracleComp.interpret _ A)]
  refine congrArg _ (funext fun ⟨ms₁, ms₂⟩ => ?_)
  simp [interpret_evalPerm_absorbQueryFrom]

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

omit [AddGroup R] [Zero C] in
private lemma run_interpret_fixCoins_bind_suffix [Nonempty R] [Nonempty C]
    {α β : Type} (prog : ProbOracleComp (PermOracleSpec (R × C)) α)
    (next : α → ProbOracleComp (PermOracleSpec (R × C)) β)
    (ω : ProbOracleComp.Coins (prog >>= next))
    (h : Hist R C) (hb : IsPartialBijection (Hist.toCache h))
    {res : β} {h' : Hist R C}
    (hmem : (res, h') ∈ ((OracleComp.interpret histAnswer
      (ProbOracleComp.fixCoins (prog >>= next) ω)).run h).support) :
    ∃ (a : α) (h₁ : Hist R C) (ω₁ : ProbOracleComp.Coins (next a)),
      IsPartialBijection (Hist.toCache h₁) ∧
      (res, h') ∈ ((OracleComp.interpret histAnswer
        (ProbOracleComp.fixCoins (next a) ω₁)).run h₁).support := by
  induction prog generalizing h with
  | pure a => exact ⟨a, h, ω, hb, hmem⟩
  | liftBind q cont ih =>
    cases q with
    | inl k => exact ih ω.1 ω.2 h hb hmem
    | inr q' =>
      change (res, h') ∈
        ((histAnswer q' h).bind fun p =>
          (OracleComp.interpret histAnswer
            (ProbOracleComp.fixCoins (cont p.1 >>= next) (ω p.1))).run p.2).support at hmem
      supp_cases hmem with ⟨⟨a, h₁⟩, hstep, hcont⟩
      have hinv := mem_support_histAnswer_inv q' h hb hstep
      exact ih a (ω a) h₁ hinv.isPartialBijection hcont

omit [Zero C] in
private lemma absorbQueryFrom_fixCoins_mem_cache [Nonempty R] [Nonempty C] (y : R × C)
    (ms : List R) {β : Type} (k : R × C → ProbOracleComp (PermOracleSpec (R × C)) β)
    (ω : ProbOracleComp.Coins (absorbQueryFrom y ms >>= k))
    (h : Hist R C) (hb : IsPartialBijection (Hist.toCache h))
    {res : β} {h' : Hist R C}
    (hmem : (res, h') ∈
      ((OracleComp.interpret histAnswer
        (ProbOracleComp.fixCoins (absorbQueryFrom y ms >>= k) ω)).run h).support) :
    ∃ (yEnd : R × C) (h₁ : Hist R C) (ω₁ : ProbOracleComp.Coins (k yEnd)),
      IsPartialBijection (Hist.toCache h₁) ∧
      (∀ e ∈ Hist.toCache h, e ∈ Hist.toCache h₁) ∧
      (res, h') ∈
        ((OracleComp.interpret histAnswer
          (ProbOracleComp.fixCoins (k yEnd) ω₁)).run h₁).support ∧
      ∀ π : Equiv.Perm (R × C), AgreesWith (Hist.toCache h₁) π →
        yEnd = ms.foldl (absorbStep π) y ∧
        ∀ a m b, ms = a ++ m :: b →
          ∃ y', (((a.foldl (absorbStep π) y).1 + m, (a.foldl (absorbStep π) y).2), y') ∈
            Hist.toCache h₁ := by
  induction ms generalizing y h with
  | nil =>
    exact ⟨y, h, ω, hb, fun _ he => he, hmem, fun π _ =>
      ⟨rfl, fun a m b hnil => absurd hnil (by simp)⟩⟩
  | cons m₀ ms ih =>
    change (res, h') ∈
      ((histAnswer (.forward (y.1 + m₀, y.2)) h).bind fun p =>
        (OracleComp.interpret histAnswer
          (ProbOracleComp.fixCoins (absorbQueryFrom p.1 ms >>= k) (ω p.1))).run p.2).support
      at hmem
    supp_cases hmem with ⟨⟨y₁, hmid⟩, hstep, hcont⟩
    have hinv_mid := mem_support_histAnswer_inv (.forward (y.1 + m₀, y.2)) h hb hstep
    obtain ⟨yEnd, h₁, ω₁, hb₁, hsub₁, hcont₁, hcov⟩ :=
      ih y₁ (ω y₁) hmid hinv_mid.isPartialBijection hcont
    -- Lift the first forward step into the final history `h₁` and combine with the tail coverage.
    have hmem₁ := hsub₁ _ (histAnswer_forward_mem_cache (y.1 + m₀, y.2) h hb hstep)
    refine ⟨yEnd, h₁, ω₁, hb₁, fun e he => hsub₁ e (hinv_mid.subset e he), hcont₁, fun π hπ => ?_⟩
    have hy₁ : y₁ = π (y.1 + m₀, y.2) := (hπ _ hmem₁).symm
    obtain ⟨hyEnd, hcov'⟩ := hcov π hπ
    refine ⟨by simpa [List.foldl_cons, absorbStep, hy₁] using hyEnd, fun a m b heq => ?_⟩
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact ⟨y₁, hmem₁⟩
    | cons m' a' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simpa [List.foldl_cons, absorbStep, hy₁] using hcov' a' m b htail

private lemma withAbsorbEval_fixCoins_mem_cache [Nonempty R] [Nonempty C]
    (A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R))
    (ω : ProbOracleComp.Coins (withAbsorbEval A))
    {ms₁ ms₂ : List R} {h' : Hist R C}
    (hmem : ((ms₁, ms₂), h') ∈
      ((OracleComp.interpret histAnswer (ProbOracleComp.fixCoins (withAbsorbEval A) ω)).run
        []).support)
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h') π) :
    (∀ x, IsInput π ms₁ x → ∃ y, (x, y) ∈ Hist.toCache h') ∧
      (∀ x, IsInput π ms₂ x → ∃ y, (x, y) ∈ Hist.toCache h') := by
  unfold withAbsorbEval absorbQuery at hmem
  obtain ⟨⟨ms₁', ms₂'⟩, hA, ω₁, hbA, hm₁⟩ :=
    run_interpret_fixCoins_bind_suffix A
      (fun p => absorbQueryFrom 0 p.1 >>= fun _ =>
        absorbQueryFrom 0 p.2 >>= fun _ => pure (p.1, p.2))
      ω [] isPartialBijection_nil hmem
  obtain ⟨_, h₁, ω₂, hb₁, _, hm₂, hcov₁⟩ :=
    absorbQueryFrom_fixCoins_mem_cache 0 ms₁'
      (fun _ => absorbQueryFrom 0 ms₂' >>= fun _ => pure (ms₁', ms₂')) ω₁ hA hbA hm₁
  obtain ⟨_, h₂, ω₃, hb₂, hsub₂, hm₃, hcov₂⟩ :=
    absorbQueryFrom_fixCoins_mem_cache 0 ms₂'
      (fun _ => pure (ms₁', ms₂')) ω₂ h₁ hb₁ hm₂
  change ((ms₁, ms₂), h') ∈
    ((OracleComp.interpret histAnswer (pure (ms₁', ms₂'))).run h₂).support at hm₃
  simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm₃
  rcases hm₃ with ⟨⟨rfl, rfl⟩, rfl⟩
  have hπ₁ : AgreesWith (Hist.toCache h₁) π := fun e he => hπ e (hsub₂ e he)
  have hc₁ := (hcov₁ π hπ₁).2
  have hc₂ := (hcov₂ π hπ).2
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with ⟨a, m, b, rfl, rfl⟩
    obtain ⟨y, hy⟩ := hc₁ a m b rfl
    exact ⟨y, hsub₂ _ hy⟩
  · rcases hx with ⟨a, m, b, rfl, rfl⟩
    exact hc₂ a m b rfl

end AbsorbOracle

/-! ### Deterministic collision separation on bidirectional histories -/

section Claim78

variable {R C O : Type}

private lemma exists_split_of_mem_of_ne {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    (∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ b ∈ l₂) ∨ (∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ a ∈ l₂) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl ⟨[], xs, rfl, hb'⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr ⟨[], xs, rfl, ha'⟩
      · rcases ih ha' hb' with ⟨l₁, l₂, rfl, hmem⟩ | ⟨l₁, l₂, rfl, hmem⟩
        · exact Or.inl ⟨x :: l₁, l₂, rfl, hmem⟩
        · exact Or.inr ⟨x :: l₁, l₂, rfl, hmem⟩

private lemma mem_hist_of_mem_toCache {h : Hist R C} {π : Equiv.Perm (R × C)}
    (hπ : AgreesWith (Hist.toCache h) π) {x y : R × C} (hmem : (x, y) ∈ Hist.toCache h) :
    ∃ isFwd : Bool, HistEntry.mk isFwd x (π x) ∈ h := by
  rcases List.mem_map.mp hmem with ⟨⟨isFwd, inp, outp⟩, he, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hye : π inp = outp := hπ (inp, outp) (List.mem_map.mpr ⟨⟨isFwd, inp, outp⟩, he, rfl⟩)
  exact ⟨isFwd, hye.symm ▸ he⟩

variable [Zero C] [DecidableEq C] [DecidableEq O]

/-- Safety conditions satisfied by a fresh forward permutation query with output `y` relative to
prior history `h`: `y` has nonzero capacity and collides with no prior capacity or output. -/
private structure FwdStepSafe (out : R × C → O) (h : Hist R C) (y : R × C) : Prop where
  cap_ne_zero : y.2 ≠ 0
  cap_ne_prev_out : ∀ prev ∈ h, y.2 ≠ prev.output.2
  cap_ne_prev_in : ∀ prev ∈ h, y.2 ≠ prev.input.2
  out_ne_prev_out : ∀ prev ∈ h, out y ≠ out prev.output

/-- Safety conditions satisfied by a fresh inverse permutation query with preimage `x` relative to
prior history `h`: `x` has nonzero capacity and collides with no prior output capacity. -/
private structure InvStepSafe (h : Hist R C) (x : R × C) : Prop where
  cap_ne_zero : x.2 ≠ 0
  cap_ne_prev_out : ∀ prev ∈ h, x.2 ≠ prev.output.2

private lemma stepBad_eq_false_of_isGoodHist_split (out : R × C → O) {h h₁ h₂ : Hist R C}
    {e : HistEntry R C} (hgood : isGoodHist out h = true) (hsplit : h = h₁ ++ e :: h₂) :
    stepBad out h₂ e = false := by
  subst hsplit
  induction h₁ with
  | nil =>
    simp only [List.nil_append, isGoodHist_cons, Bool.and_eq_true, Bool.not_eq_true'] at hgood
    exact hgood.1
  | cons x xs ih =>
    simp only [List.cons_append, isGoodHist_cons, Bool.and_eq_true] at hgood
    exact ih hgood.2

private lemma fwdStepSafe_of_stepBad_eq_false {out : R × C → O} {h₂ : Hist R C} {x y : R × C}
    (hb : stepBad out h₂ ⟨true, x, y⟩ = false) :
    FwdStepSafe out h₂ y := by
  simp only [stepBad, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_false] at hb
  rcases hb with ⟨hzero, hall⟩
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hall
  exact ⟨hzero, fun prev hp => (hall prev hp).left.left,
    fun prev hp => (hall prev hp).left.right, fun prev hp => (hall prev hp).right⟩

private lemma invStepSafe_of_stepBad_eq_false {out : R × C → O} {h₂ : Hist R C} {x y : R × C}
    (hb : stepBad out h₂ ⟨false, x, y⟩ = false) :
    InvStepSafe h₂ x := by
  simp only [stepBad, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, List.any_eq_false] at hb
  refine ⟨hb.1, fun prev hprev => ?_⟩
  simpa only [decide_eq_true_eq] using hb.2 prev hprev

variable [AddGroup R]

/-- The permutation input evaluated when absorbing block `m` immediately after prefix `a`. -/
private def absorbInput (π : R × C → R × C) (a : List R) (m : R) : R × C :=
  ((absorb π a).1 + m, (absorb π a).2)

/-- In a cons-ordered history `h`, entry `newer` was recorded strictly after entry `older`. -/
private def LoggedAfter (h : Hist R C) (newer older : HistEntry R C) : Prop :=
  ∃ h₁ h₂, h = h₁ ++ newer :: h₂ ∧ older ∈ h₂

/-- Forward-query witness for the final absorption step of `a ++ [m]`: the step appears as a
forward entry in `h`, and whenever `a` is nonempty it was logged strictly after the preceding
step. -/
private structure FwdTrace (h : Hist R C) (π : Equiv.Perm (R × C)) (a : List R) (m : R) :
    Prop where
  mem : HistEntry.mk true (absorbInput π a m) (π (absorbInput π a m)) ∈ h
  after_prev : ∀ a₀ m₀, a = a₀ ++ [m₀] →
    LoggedAfter h
      (HistEntry.mk true (absorbInput π a m) (π (absorbInput π a m)))
      (HistEntry.mk true (absorbInput π a₀ m₀) (π (absorbInput π a₀ m₀)))

private lemma step_input_ne_prev_of_isGoodHist (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hgood : isGoodHist out h = true) {a₀ : List R} {m₀ m : R}
    (htrace : FwdTrace h π a₀ m₀) :
    absorbInput π (a₀ ++ [m₀]) m ≠ absorbInput π a₀ m₀ := by
  intro hxEq
  have hx_cap : (absorbInput π (a₀ ++ [m₀]) m).2 = (π (absorbInput π a₀ m₀)).2 := by
    simp [absorbInput, absorb_concat]
  rcases List.append_of_mem htrace.mem with ⟨_, _, hsp⟩
  have hsafe := fwdStepSafe_of_stepBad_eq_false (stepBad_eq_false_of_isGoodHist_split out hgood hsp)
  obtain rfl | ⟨a₀₀, m₀₀, rfl⟩ := List.eq_nil_or_concat a₀
  · exact hsafe.cap_ne_zero (hx_cap.symm.trans (congrArg Prod.snd hxEq))
  · rw [List.concat_eq_append] at *
    obtain ⟨_, _, hsp', hmem₀₀⟩ := htrace.after_prev a₀₀ m₀₀ rfl
    have hsafe' :=
      fwdStepSafe_of_stepBad_eq_false (stepBad_eq_false_of_isGoodHist_split out hgood hsp')
    have hcap₀ : (absorbInput π (a₀₀ ++ [m₀₀]) m₀).2 = (π (absorbInput π a₀₀ m₀₀)).2 := by
      simp [absorbInput, absorb_concat]
    exact hsafe'.cap_ne_prev_out _ hmem₀₀ ((hx_cap.symm.trans (congrArg Prod.snd hxEq)).trans hcap₀)

private lemma isInput_mem_fwd_of_isGoodHist (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h) π)
    (hgood : isGoodHist out h = true) :
    ∀ ms : List R, (∀ x, IsInput π ms x → ∃ y, (x, y) ∈ Hist.toCache h) →
      ∀ a m, ms = a ++ [m] → FwdTrace h π a m := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil => exact fun _ _ _ heq => absurd heq (by simp)
  | append_singleton a m ih =>
    intro hcov a' m' heq
    rcases List.append_inj_left' heq rfl with rfl
    have hmeq : m = m' := by simpa using List.append_inj_right' heq rfl
    subst hmeq
    -- Recover the history entry for the final absorption input `absorbInput π a m`.
    obtain ⟨y, hy⟩ := hcov (absorbInput π a m) (isInput_concat π a m)
    obtain ⟨isFwd, heMem⟩ := mem_hist_of_mem_toCache hπ hy
    obtain rfl | ⟨a₀, m₀, rfl⟩ := List.eq_nil_or_concat a
    · -- First block: input capacity is `0`, ruling out an inverse query.
      rcases List.append_of_mem heMem with ⟨_, _, hsp⟩
      have hbad := stepBad_eq_false_of_isGoodHist_split out hgood hsp
      cases isFwd with
      | true => exact ⟨heMem, fun _ _ hnil => absurd hnil (by simp)⟩
      | false =>
        exact absurd (rfl : (absorbInput π [] m).2 = 0)
          (invStepSafe_of_stepBad_eq_false hbad).cap_ne_zero
    · -- Subsequent block: compare the ordering of `x` against the preceding forward entry `x₀`.
      rw [List.concat_eq_append] at *
      let x := absorbInput π (a₀ ++ [m₀]) m
      let x₀ := absorbInput π a₀ m₀
      have htrace₀ := ih (fun z hz => hcov z (hz.append_right [m])) a₀ m₀ rfl
      have hx_cap : x.2 = (π x₀).2 := by simp [x, x₀, absorbInput, absorb_concat]
      have hxne : x ≠ x₀ := step_input_ne_prev_of_isGoodHist out hgood htrace₀
      have hneEntry : HistEntry.mk isFwd x (π x) ≠ HistEntry.mk true x₀ (π x₀) :=
        fun hEq => hxne (congrArg HistEntry.input hEq)
      rcases exists_split_of_mem_of_ne heMem htrace₀.mem hneEntry with
        ⟨h₁, h₂, hsp, hmem₂⟩ | ⟨_, _, hsp, hmem₂⟩
      · have hbad := stepBad_eq_false_of_isGoodHist_split out hgood hsp
        cases isFwd with
        | false =>
          exact absurd hx_cap ((invStepSafe_of_stepBad_eq_false hbad).cap_ne_prev_out _ hmem₂)
        | true =>
          refine ⟨heMem, fun a₀' m₀' hEq => ?_⟩
          rcases List.append_inj_left' hEq rfl with rfl
          have hm' : m₀ = m₀' := by simpa using List.append_inj_right' hEq rfl
          subst hm'
          exact ⟨h₁, h₂, hsp, hmem₂⟩
      · have hsafe :=
          fwdStepSafe_of_stepBad_eq_false (stepBad_eq_false_of_isGoodHist_split out hgood hsp)
        exact absurd hx_cap.symm (hsafe.cap_ne_prev_in _ hmem₂)

private lemma isInput_mem_fwd_all (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h) π)
    (hgood : isGoodHist out h = true) {ms : List R}
    (hcov : ∀ x, IsInput π ms x → ∃ y, (x, y) ∈ Hist.toCache h)
    {x : R × C} (hx : IsInput π ms x) :
    HistEntry.mk true x (π x) ∈ h := by
  rcases hx with ⟨a, m, b, rfl, rfl⟩
  have hcov' : ∀ z, IsInput π (a ++ [m]) z → ∃ y, (z, y) ∈ Hist.toCache h :=
    fun z hz => hcov z (by simpa [List.append_assoc] using hz.append_right b)
  exact (isInput_mem_fwd_of_isGoodHist out hπ hgood (a ++ [m]) hcov' a m rfl).mem

private lemma not_isGoodHist_of_out_eq (out : R × C → O) {h : Hist R C}
    {π : Equiv.Perm (R × C)} (hπ : AgreesWith (Hist.toCache h) π)
    {ms₁ ms₂ : List R} (hms₁ : ms₁ ≠ []) (hms₂ : ms₂ ≠ []) (hne : ms₁ ≠ ms₂)
    (hcov₁ : ∀ x, IsInput π ms₁ x → ∃ y, (x, y) ∈ Hist.toCache h)
    (hcov₂ : ∀ x, IsInput π ms₂ x → ∃ y, (x, y) ∈ Hist.toCache h)
    (hout : out (absorb π ms₁) = out (absorb π ms₂)) :
    isGoodHist out h = false := by
  by_contra hgood
  have hg : isGoodHist out h = true := by simpa using hgood
  have hfwd : ∀ x, (IsInput π ms₁ x ∨ IsInput π ms₂ x) → HistEntry.mk true x (π x) ∈ h :=
    fun x hx => hx.elim (isInput_mem_fwd_all out hπ hg hcov₁)
      (isInput_mem_fwd_all out hπ hg hcov₂)
  have hsafe : ∀ {h₁ h₂ x}, h = h₁ ++ HistEntry.mk true x (π x) :: h₂ → FwdStepSafe out h₂ (π x) :=
    fun hsp => fwdStepSafe_of_stepBad_eq_false (stepBad_eq_false_of_isGoodHist_split out hg hsp)
  -- Any two distinct forward entries in a good history disagree on both capacity and output.
  have hpair : ∀ x x' : R × C, HistEntry.mk true x (π x) ∈ h → HistEntry.mk true x' (π x') ∈ h →
      x ≠ x' → (π x).2 ≠ (π x').2 ∧ out (π x) ≠ out (π x') := by
    intro x x' hx hx' hxx'
    rcases exists_split_of_mem_of_ne hx hx' (fun hE => hxx' (congrArg HistEntry.input hE)) with
      ⟨_, _, hsp, hm⟩ | ⟨_, _, hsp, hm⟩
    · exact ⟨(hsafe hsp).cap_ne_prev_out _ hm, (hsafe hsp).out_ne_prev_out _ hm⟩
    · exact ⟨((hsafe hsp).cap_ne_prev_out _ hm).symm, ((hsafe hsp).out_ne_prev_out _ hm).symm⟩
  -- Claim 7.8 yields E1 (output collision), E2 (zero capacity), or E3 (capacity collision).
  rcases badEvent_of_out_eq π out hms₁ hms₂ hne hout with
    ⟨x, x', hx, hx', hxx', heq⟩ | ⟨x, hx, h0⟩ | ⟨x, x', hx, hx', hxx', heq⟩
  · exact (hpair x x' (hfwd x hx) (hfwd x' hx') hxx').2 heq
  · rcases List.append_of_mem (hfwd x hx) with ⟨_, _, hsp⟩
    exact (hsafe hsp).cap_ne_zero h0
  · exact (hpair x x' (hfwd x hx) (hfwd x' hx') hxx').1 heq

end Claim78

/-! ### Probabilistic bad-event bounds and block-level collision security -/

section Claim79

private lemma card_filter_snd_eq {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (c₀ : C) :
    (Finset.univ.filter fun y : R × C => y.2 = c₀).card = Fintype.card R := by
  classical
  have heq : (Finset.univ.filter fun y : R × C => y.2 = c₀) =
      Finset.univ.image (fun r : R => (r, c₀)) := by
    ext ⟨r, c⟩
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]

private lemma card_filter_or_le {α : Type*} [Fintype α] (p q : α → Bool) :
    (Finset.univ.filter fun x : α => (p x || q x) = true).card ≤
      (Finset.univ.filter fun x : α => p x = true).card +
      (Finset.univ.filter fun x : α => q x = true).card := by
  classical
  have hsub : (Finset.univ.filter fun x : α => (p x || q x) = true) ⊆
      (Finset.univ.filter fun x : α => p x = true) ∪
      (Finset.univ.filter fun x : α => q x = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
      Finset.mem_union] at hx ⊢
    exact hx
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma card_filter_any_le {α β : Type*} [Fintype α] (l : List β) (p : β → α → Bool)
    (B : ℕ) (hp : ∀ b, (Finset.univ.filter fun x : α => p b x = true).card ≤ B) :
    (Finset.univ.filter fun x : α => (l.any fun b => p b x) = true).card ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hstep := card_filter_or_le (p b) (fun x => bs.any fun b => p b x)
    have hlt : (Finset.univ.filter fun x : α => ((b :: bs).any fun b => p b x) = true).card ≤
        (Finset.univ.filter fun x : α => p b x = true).card +
        (Finset.univ.filter fun x : α => (bs.any fun b => p b x) = true).card := by
      convert hstep using 2
      · simp [List.any_cons]
    have hadd := Nat.add_le_add (hp b) ih
    rw [List.length_cons, Nat.add_mul, one_mul]
    omega

private lemma card_stepBad_fwd_le {R C O : Type} [Zero C] [Fintype R] [Fintype C]
    [DecidableEq C] [DecidableEq O] (out : R × C → O) {fiberBound : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    (h : Hist R C) (x : R × C) :
    (Finset.univ.filter fun y : R × C => stepBad out h ⟨true, x, y⟩ = true).card ≤
      h.length * (2 * Fintype.card R + fiberBound) + Fintype.card R := by
  have hprev : ∀ e : HistEntry R C,
      (Finset.univ.filter fun y : R × C =>
        (decide (y.2 = e.output.2) || decide (y.2 = e.input.2) ||
          decide (out y = out e.output)) = true).card ≤ 2 * Fintype.card R + fiberBound := by
    intro e
    have he1 := card_filter_or_le
      (fun y : R × C => decide (y.2 = e.output.2) || decide (y.2 = e.input.2))
      (fun y : R × C => decide (out y = out e.output))
    have he2 := card_filter_or_le
      (fun y : R × C => decide (y.2 = e.output.2))
      (fun y : R × C => decide (y.2 = e.input.2))
    have hc1 : (Finset.univ.filter fun y : R × C => decide (y.2 = e.output.2) = true).card =
        Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq e.output.2
    have hc2 : (Finset.univ.filter fun y : R × C => decide (y.2 = e.input.2) = true).card =
        Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq e.input.2
    have hc3 : (Finset.univ.filter fun y : R × C => decide (out y = out e.output) = true).card ≤
        fiberBound := by simpa only [decide_eq_true_eq] using hfiber (out e.output)
    omega
  unfold stepBad
  simp only [↓reduceIte]
  have h0 : (Finset.univ.filter fun y : R × C => decide (y.2 = 0) = true).card =
      Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq (0 : C)
  have h1 := card_filter_any_le h _ _ hprev
  exact (card_filter_or_le _ _).trans (by omega)

private lemma card_stepBad_inv_le {R C O : Type} [Zero C] [Fintype R] [Fintype C]
    [DecidableEq C] [DecidableEq O] (out : R × C → O) (h : Hist R C) (y : R × C) :
    (Finset.univ.filter fun x : R × C => stepBad out h ⟨false, x, y⟩ = true).card ≤
      h.length * Fintype.card R + Fintype.card R := by
  have hprev : ∀ e : HistEntry R C,
      (Finset.univ.filter fun x : R × C => decide (x.2 = e.output.2) = true).card ≤
        Fintype.card R := fun e => by
    simpa only [decide_eq_true_eq] using (card_filter_snd_eq e.output.2).le
  unfold stepBad
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0 : (Finset.univ.filter fun x : R × C => decide (x.2 = 0) = true).card =
      Fintype.card R := by simpa only [decide_eq_true_eq] using card_filter_snd_eq (0 : C)
  have h1 := card_filter_any_le h _ _ hprev
  exact (card_filter_or_le _ _).trans (by omega)

private lemma toOuterMeasure_uniformOfFinset_filter_le {α : Type*} [Fintype α]
    (s : Finset α) (hs : s.Nonempty) (p : α → Bool) {M D : ℕ}
    (hM : (Finset.univ.filter fun a : α => p a = true).card ≤ M)
    (hcard : D ≤ s.card) :
    (PMF.uniformOfFinset s hs).toOuterMeasure {a | p a = true} ≤ (M : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFinset]
  have hsub : (s.filter fun a => a ∈ {x | p x = true}).card ≤ M :=
    (Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at ha ⊢
      exact ha.2).trans hM
  have hinv : (s.card : ℝ≥0∞)⁻¹ ≤ (D : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hcard)
  exact mul_le_mul' (Nat.cast_le.mpr hsub) hinv

private lemma toOuterMeasure_uniformMiss_bad_le {R C O : Type} [Zero C] [Fintype R] [Fintype C]
    [DecidableEq C] [DecidableEq O] (out : R × C → O) (h : Hist R C)
    (hgood : isGoodHist out h = true) {s : Finset (R × C)} (hs : s.Nonempty)
    (mkEntry : R × C → HistEntry R C) {M Q : ℕ}
    (hM : (Finset.univ.filter fun z : R × C => stepBad out h (mkEntry z) = true).card ≤ M)
    (hge : Fintype.card (R × C) - (Hist.toCache h).length ≤ s.card) (hlen : h.length ≤ Q) :
    ((PMF.uniformOfFinset s hs).map fun z => (z, mkEntry z :: h)).toOuterMeasure
        {p | isGoodHist out p.2 = false} ≤
      (M : ℝ≥0∞) * ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_map_apply]
  have hset : (fun z => (z, mkEntry z :: h)) ⁻¹' {p | isGoodHist out p.2 = false} =
      {z | stepBad out h (mkEntry z) = true} := by
    ext z
    simp [hgood]
  rw [hset]
  have hcard : Fintype.card R * Fintype.card C - Q ≤ s.card :=
    (Nat.sub_le_sub_left (Hist.length_toCache h ▸ hlen) _).trans (Fintype.card_prod R C ▸ hge)
  exact toOuterMeasure_uniformOfFinset_filter_le s hs _ hM hcard

variable {R C O : Type} [Zero C] [Fintype R] [Fintype C] [DecidableEq R]
  [DecidableEq C] [Nonempty R] [DecidableEq O]

private lemma toOuterMeasure_histAnswer_bad_le [Nonempty C] (out : R × C → O) {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    (q : PermQuery (R × C)) (h : Hist R C)
    (hb : IsPartialBijection (Hist.toCache h)) (hgood : isGoodHist out h = true)
    (hlen : h.length ≤ Q) :
    (histAnswer q h).toOuterMeasure {p | isGoodHist out p.2 = false} ≤
      ((h.length * (2 * Fintype.card R + fiberBound) + Fintype.card R : ℕ) : ℝ≥0∞) *
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  cases q with
  | forward x =>
    simp only [histAnswer]
    cases hx : (Hist.toCache h).lookup x with
    | some y =>
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, Bool.true_eq_false,
        ↓reduceIte]
      exact zero_le
    | none =>
      have hne := hb.unusedRange_nonempty hx
      simp only [hne, ↓reduceDIte]
      exact toOuterMeasure_uniformMiss_bad_le out h hgood hne (fun y => ⟨true, x, y⟩)
        (card_stepBad_fwd_le out hfiber h x) (card_unusedRange_ge _) hlen
  | inverse y =>
    simp only [histAnswer]
    cases hy : invLookup (Hist.toCache h) y with
    | some x =>
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, Bool.true_eq_false,
        ↓reduceIte]
      exact zero_le
    | none =>
      have hne := hb.unusedDomain_nonempty hy
      simp only [hne, ↓reduceDIte]
      have hM : (Finset.univ.filter fun x : R × C => stepBad out h ⟨false, x, y⟩ = true).card ≤
          h.length * (2 * Fintype.card R + fiberBound) + Fintype.card R := by
        have hinv := card_stepBad_inv_le out h y
        have : h.length * Fintype.card R ≤ h.length * (2 * Fintype.card R + fiberBound) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact toOuterMeasure_uniformMiss_bad_le out h hgood hne (fun x => ⟨false, x, y⟩)
        hM (card_unusedDomain_ge _) hlen

private lemma toOuterMeasure_not_isGoodHist_le {β : Type} (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    {program : OracleComp (PermOracleSpec (R × C)) β} (hb : IsQueryBounded program Q) :
    ((OracleComp.interpret (@histAnswer R C _ _ _ _ _ ⟨0⟩) program).run []).toOuterMeasure
        {x | isGoodHist out x.2 = false} ≤
      ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0∞) *
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty C := ⟨0⟩
  set A := 2 * Fintype.card R + fiberBound
  set D : ℝ≥0∞ := ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹
  have h := Game.toOuterMeasure_bad_le_sum_Ico_of_isCostBounded (fun _ => 1)
    (fun h : Hist R C => IsPartialBijection (Hist.toCache h))
    (fun h => isGoodHist out h = false) List.length Q
    (fun i => ((i * A + Fintype.card R : ℕ) : ℝ≥0∞) * D)
    (fun _ _ _ _ hij => by
      dsimp only
      gcongr)
    (fun q h hpb hnb hlen => by
      simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton] using
        toOuterMeasure_histAnswer_bad_le (Q := Q) out hfiber q h hpb
          (Bool.eq_true_of_not_eq_false hnb) (by omega))
    (fun q h hpb _ _ y hy _ =>
      let hinv := mem_support_histAnswer_inv q h hpb hy
      ⟨hinv.isPartialBijection, hinv.length_le⟩)
    hb (s := []) isPartialBijection_nil (fun h => Bool.false_ne_true h.symm) (by simp)
  refine h.trans_eq ?_
  have hsq : 2 * Q.choose 2 + Q = Q ^ 2 := by
    rw [Nat.choose_two_right, sq]
    cases Q with
    | zero => simp
    | succ k =>
      have hdiv : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (k + 1)))
      rw [Nat.add_sub_cancel, hdiv]
      ring
  have hnat : Q.choose 2 * A + Q * Fintype.card R =
      Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound := by
    dsimp only [A]
    rw [← hsq]
    ring
  simp only [List.length_nil, zero_add, Nat.Ico_zero_eq_range, ← Finset.sum_mul, ← Nat.cast_sum,
    Finset.sum_add_distrib, Finset.sum_range_id, ← Nat.choose_two_right, Finset.sum_const,
    Finset.card_range, smul_eq_mul, hnat]

end Claim79

section BlockCollisionExp

variable {R C O : Type} [AddGroup R] [Zero C] [Fintype R] [Fintype C] [DecidableEq R]
  [DecidableEq C] [DecidableEq O]

/-- Adaptive randomized bidirectional ideal-permutation block-collision experiment: sample a
uniform permutation `π : Equiv.Perm (R × C)`, run `A` with private uniform coins and forward and
inverse oracle access `evalPerm π`, and win iff `A` outputs distinct nonempty block sequences with
equal `out (absorb π ·)`. -/
@[expose] noncomputable def spongeBlockCollisionExp (out : R × C → O)
    (A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A).map
      fun (ms₁, ms₂) =>
        decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂))

private lemma spongeBlockCollisionExp_eq_coinLaw_bind (out : R × C → O)
    (A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)) :
    spongeBlockCollisionExp out A =
      (ProbOracleComp.coinLaw (withAbsorbEval A)).bind fun ω =>
        (PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
          (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
            (ProbOracleComp.fixCoins (withAbsorbEval A) ω)).map fun (ms₁, ms₂) =>
              decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧
                out (absorb π ms₁) = out (absorb π ms₂)) := by
  unfold spongeBlockCollisionExp
  have hinner (π : Equiv.Perm (R × C)) :
      OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A =
        (ProbOracleComp.coinLaw (withAbsorbEval A)).bind fun ω =>
          OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
            (ProbOracleComp.fixCoins (withAbsorbEval A) ω) := by
    rw [← interpret_evalPerm_withAbsorbEval π A, ProbOracleComp.bind_interpret_fixCoins]
  simp_rw [hinner, PMF.map_bind]
  exact PMF.bind_comm _ _ _

private lemma spongeBlockCollisionExp_fixCoins_true_le_not_isGoodHist
    [Nonempty R] [Nonempty C] (out : R × C → O)
    (A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R))
    (ω : ProbOracleComp.Coins (withAbsorbEval A)) :
    ((PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
        (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
          (ProbOracleComp.fixCoins (withAbsorbEval A) ω)).map fun (ms₁, ms₂) =>
            decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂)))
        true ≤
      ((OracleComp.interpret histAnswer
        (ProbOracleComp.fixCoins (withAbsorbEval A) ω)).run []).toOuterMeasure
          {x | isGoodHist out x.2 = false} := by
  let p := ProbOracleComp.fixCoins (withAbsorbEval A) ω
  let win : (List R × List R) × Equiv.Perm (R × C) → Bool := fun ((ms₁, ms₂), π) =>
    decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂))
  -- Rewrite the eager ideal-permutation experiment via lazy history sampling and completion.
  have heq_lhs :
      ((PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
        (OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) p).map fun (ms₁, ms₂) =>
          decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂)))
        true =
      ((((OracleComp.interpret histAnswer p).run []).bind fun (res, h') =>
        (complete (Hist.toCache h')).map (res, ·)).map win) true :=
    congrArg (fun μ : PMF Bool => μ true) (by
      rw [run_interpret_histAnswer_complete p]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl)
  rw [heq_lhs, PMF.map_bind, PMF.bind_apply, PMF.toOuterMeasure_apply]
  -- Compare termwise over reachable `(output, history)` pairs.
  refine tsum_le_tsum fun ⟨⟨ms₁, ms₂⟩, h'⟩ => ?_
  by_cases hmem : ((ms₁, ms₂), h') ∈ ((OracleComp.interpret histAnswer p).run []).support
  · by_cases hg : isGoodHist out h' = false
    · rw [Set.indicator_of_mem (hg : ((ms₁, ms₂), h') ∈ {x | isGoodHist out x.2 = false})]
      exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
    · -- Good histories admit no consistent completion that yields a block collision.
      have hzero : (((complete (Hist.toCache h')).map ((ms₁, ms₂), ·)).map win) true = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro htrue
        simp only [PMF.mem_support_map_iff] at htrue
        rcases htrue with ⟨⟨_, π⟩, ⟨π', hπmem, hEq⟩, hwin⟩
        rcases Prod.mk.inj hEq with ⟨hresEq, hπEq⟩
        subst hresEq hπEq
        obtain ⟨hb', _⟩ :=
          run_interpret_histAnswer_inv p [] [] isPartialBijection_nil (fun _ h => h) hmem
        have hne : (extPerms (Hist.toCache h')).Nonempty := extPerms_nonempty_iff.mpr hb'
        have hπag : AgreesWith (Hist.toCache h') π' := mem_extPerms_iff.mp
          (by simpa [complete, hne, PMF.mem_support_uniformOfFinset_iff] using hπmem)
        obtain ⟨hc₁, hc₂⟩ := withAbsorbEval_fixCoins_mem_cache A ω hmem hπag
        rcases of_decide_eq_true hwin with ⟨hms₁, hms₂, hne, hout⟩
        exact hg (not_isGoodHist_of_out_eq out hπag hms₁ hms₂ hne hc₁ hc₂ hout)
      rw [hzero, mul_zero]
      exact zero_le
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]
    exact zero_le

/-- Exact without-replacement block-level ideal-permutation collision bound (step after
[KatzLindell2020], Section 7.3.3; leaves source-locator audit open under `#5293`): when
`withAbsorbEval A` makes at most `Q < |R| * |C|` external queries, the randomized adversary `A`
finds a collision with probability at most `(Q ^ 2 * |R| + Q.choose 2 * fiberBound) /
(|R| * |C| - Q)`. -/
theorem succProbability_spongeBlockCollisionExp_le_exact (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    (hQ : Q < Fintype.card R * Fintype.card C)
    {A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)}
    (hbound : (withAbsorbEval A).IsQueryBounded Q) :
    Game.succProbability (spongeBlockCollisionExp out A) ≤
      ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0) /
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0) := by
  have : Nonempty R := ⟨0⟩
  have : Nonempty C := ⟨0⟩
  rw [Game.succProbability, spongeBlockCollisionExp_eq_coinLaw_bind]
  -- Pick a worst-case coin tape `ω` attaining at least the expected winning probability.
  obtain ⟨ω, -, hω⟩ := Probability.PMF.exists_bind_apply_le
    (ProbOracleComp.coinLaw (withAbsorbEval A))
    (fun ω => (PMF.uniformOfFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
        (ProbOracleComp.fixCoins (withAbsorbEval A) ω)).map fun (ms₁, ms₂) =>
          decide (ms₁ ≠ [] ∧ ms₂ ≠ [] ∧ ms₁ ≠ ms₂ ∧ out (absorb π ms₁) = out (absorb π ms₂)))
    true
  have hdet := ProbOracleComp.isQueryBounded_fixCoins hbound ω
  have hle := hω.trans ((spongeBlockCollisionExp_fixCoins_true_le_not_isGoodHist out A ω).trans
    (toOuterMeasure_not_isGoodHist_le out hfiber hdet))
  have hDpos : 0 < Fintype.card R * Fintype.card C - Q := Nat.sub_pos_of_lt hQ
  have htop : ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0∞) *
      ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hDpos.ne'))
  have hnn := ENNReal.toNNReal_mono htop hle
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast, ← div_eq_mul_inv] at hnn
  exact hnn

/-- Unconditional block-level ideal-permutation collision bound (step after [KatzLindell2020],
Section 7.3.3; leaves source-locator audit open under `#5293`): for every `Q : ℕ` (with no side
condition on `Q` vs `|R| * |C|`), any randomized adversary whose post-evaluated execution
`withAbsorbEval A` makes at most `Q` external queries finds a collision with probability at most
`2 * Q ^ 2 / |C| + 2 * Q.choose 2 * fiberBound / (|R| * |C|)`. -/
theorem succProbability_spongeBlockCollisionExp_le (out : R × C → O)
    {fiberBound Q : ℕ}
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : R × C => out y = o).card ≤ fiberBound)
    {A : ProbOracleComp (PermOracleSpec (R × C)) (List R × List R)}
    (hbound : (withAbsorbEval A).IsQueryBounded Q) :
    Game.succProbability (spongeBlockCollisionExp out A) ≤
      (2 * (Q ^ 2 : ℝ≥0)) / (Fintype.card C : ℝ≥0) +
        (2 * (Q.choose 2 : ℝ≥0) * (fiberBound : ℝ≥0)) /
          ((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) := by
  have hRpos : (0 : ℝ≥0) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hCpos : (0 : ℝ≥0) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℝ≥0) < (Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0) := mul_pos hRpos hCpos
  by_cases h2Q : 2 * Q ≤ Fintype.card R * Fintype.card C
  · -- Regime `2 * Q ≤ |R| * |C|`: the exact denominator is at least `(|R| * |C|) / 2`.
    have hNnat : 0 < Fintype.card R * Fintype.card C :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hQ : Q < Fintype.card R * Fintype.card C := by omega
    have hexact := succProbability_spongeBlockCollisionExp_le_exact out hfiber hQ hbound
    refine hexact.trans ?_
    have hD_ge : ((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) / 2 ≤
        ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
      exact_mod_cast (by omega : Fintype.card R * Fintype.card C ≤
        (Fintype.card R * Fintype.card C - Q) * 2)
    have hstep : ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0) /
          ((Fintype.card R * Fintype.card C - Q : ℕ) : ℝ≥0) ≤
        ((Q ^ 2 * Fintype.card R + Q.choose 2 * fiberBound : ℕ) : ℝ≥0) /
          (((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) / 2) :=
      div_le_div_of_nonneg_left zero_le (div_pos hNpos (by norm_num)) hD_ge
    refine hstep.trans_eq ?_
    push_cast
    rw [div_div_eq_mul_div, add_mul, add_div]
    congr 1
    · have hrew : (Q : ℝ≥0) ^ 2 * (Fintype.card R : ℝ≥0) * 2 /
          ((Fintype.card R : ℝ≥0) * (Fintype.card C : ℝ≥0)) =
          (2 * (Q : ℝ≥0) ^ 2 * (Fintype.card R : ℝ≥0)) /
          ((Fintype.card C : ℝ≥0) * (Fintype.card R : ℝ≥0)) := by ring
      rw [hrew, mul_div_mul_right _ _ hRpos.ne']
    · ring
  · -- Regime `|R| * |C| < 2 * Q`: the first term already exceeds `1 ≥ succProbability`.
    have hCle : Fintype.card C ≤ 2 * Q ^ 2 :=
      (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
        (le_trans (by omega : Fintype.card R * Fintype.card C ≤ 2 * Q)
          (Nat.mul_le_mul_left 2 (Nat.le_pow two_pos)))
    have hone : (1 : ℝ≥0) ≤ (2 * (Q ^ 2 : ℝ≥0)) / (Fintype.card C : ℝ≥0) :=
      (le_div_iff₀ hCpos).mpr (by simpa [one_mul] using (Nat.cast_le (α := ℝ≥0)).mpr hCle)
    exact (Game.succProbability_le_one _).trans (hone.trans le_self_add)

end BlockCollisionExp

/-! ### Bit-string construction and asymptotic `Negligible` collision resistance -/

section BitStringSponge

open BitString

/-- Output projection extracting the first `v` bits of an `(r + c)`-bit sponge state
`(rate, capacity) : BitString r × BitString c` (after [KatzLindell2020], Section 7.3.3,
Construction 7.6). -/
@[expose] def prefixBits {r c : ℕ} (v : ℕ) (hv : v ≤ r + c)
    (y : BitString r × BitString c) : BitString v :=
  fun i => if h : i.val < r then y.1 ⟨i.val, h⟩ else y.2 ⟨i.val - r, by omega⟩

private def splitStateEquiv {r c v : ℕ} (hv : v ≤ r + c) :
    (BitString r × BitString c) ≃ BitString v × BitString (r + c - v) where
  toFun y :=
    (prefixBits v hv y,
      fun j => if h : v + j.val < r then y.1 ⟨v + j.val, h⟩ else y.2 ⟨v + j.val - r, by omega⟩)
  invFun p :=
    (fun i => if h : i.val < v then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - v, by omega⟩,
     fun j => if h : r + j.val < v then p.1 ⟨r + j.val, h⟩ else p.2 ⟨r + j.val - v, by omega⟩)
  left_inv y := by
    ext i
    · dsimp only [prefixBits]
      split_ifs <;> first | rfl | omega | exact congrArg y.1 (Fin.ext (by grind))
    · dsimp only [prefixBits]
      split_ifs <;> first | omega | exact congrArg y.2 (Fin.ext (by grind))
  right_inv p := by
    ext i
    · dsimp only [prefixBits]
      split_ifs <;> first | rfl | omega | exact congrArg p.1 (Fin.ext (by grind))
    · dsimp only [prefixBits]
      split_ifs <;> first | omega | exact congrArg p.2 (Fin.ext (by grind))

/-- Every `v`-bit output `o : BitString v` has exactly `2 ^ (r + c - v)` preimages under
`prefixBits v hv`. -/
theorem card_filter_prefixBits {r c v : ℕ} (hv : v ≤ r + c) (o : BitString v) :
    (Finset.univ.filter fun y : BitString r × BitString c => prefixBits v hv y = o).card =
      2 ^ (r + c - v) := by
  let e := splitStateEquiv hv
  have hbij : (Finset.univ.filter fun y : BitString r × BitString c => prefixBits v hv y = o) =
      Finset.univ.image (fun z : BitString (r + c - v) => e.symm (o, z)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨(e y).2, ?_⟩
      have heq : (o, (e y).2) = e y := Prod.ext hy.symm rfl
      rw [heq, e.symm_apply_apply]
    · rintro ⟨z, rfl⟩
      exact congrArg Prod.fst (e.apply_symm_apply (o, z))
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Adaptive randomized bidirectional ideal-permutation collision experiment for Construction 7.6
(`Sponge.hash` with `k + 1` squeezing outputs): sample a uniform permutation `π` on
`BitString r × BitString c`, run `A` with private uniform coins and forward/inverse oracle access
`evalPerm π`, and win iff `A` outputs distinct bit-string messages `m₁ ≠ m₂` with
`hash π out (k + 1) m₁ = hash π out (k + 1) m₂`. -/
@[expose] noncomputable def spongeHashCollisionExp (r c : ℕ) {O : Type} [DecidableEq O]
    (out : BitString r × BitString c → O) (k : ℕ)
    (A : ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)) :
    Game :=
  (PMF.uniformOfFintype (Equiv.Perm (BitString r × BitString c))).bind fun π =>
    (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A).map
      fun (m₁, m₂) => decide (m₁ ≠ m₂ ∧ hash π out (k + 1) m₁ = hash π out (k + 1) m₂)

/-- Wrap a randomized bit-string collision adversary `A` to pad its outputs into `r`-bit block
sequences and evaluate `absorb` on both via forward queries. -/
def withHashAbsorbEval (r c : ℕ)
    (A : ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)) :
    ProbOracleComp (PermOracleSpec (BitString r × BitString c))
      (List (BitString r) × List (BitString r)) :=
  withAbsorbEval (do
    let (m₁, m₂) ← A
    pure (toBlocks r (pad10star r m₁), toBlocks r (pad10star r m₂)))

/-- If `A` makes at most `qA` external queries and every output pair `(m₁, m₂) ∈ A.support` has
total padded block count at most `L`, then `withHashAbsorbEval r c A` makes at most `qA + L`
external queries. -/
theorem isQueryBounded_withHashAbsorbEval_of_length_le {r c qA L : ℕ}
    {A : ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)}
    (hA : A.IsQueryBounded qA)
    (hL : ∀ m₁ m₂ : List Bool, (m₁, m₂) ∈ A.support →
      (toBlocks r (pad10star r m₁)).length + (toBlocks r (pad10star r m₂)).length ≤ L) :
    (withHashAbsorbEval r c A).IsQueryBounded (qA + L) := by
  unfold withHashAbsorbEval withAbsorbEval
  rw [bind_assoc]
  refine hA.bind_on_support fun ⟨m₁, m₂⟩ hsupp => ?_
  rw [pure_bind]
  have h1 := isQueryBounded_absorbQuery (R := BitString r) (C := BitString c)
    (toBlocks r (pad10star r m₁))
  have h2 := isQueryBounded_absorbQuery (R := BitString r) (C := BitString c)
    (toBlocks r (pad10star r m₂))
  exact (h1.bind fun _ => h2.bind_pure).mono (hL m₁ m₂ hsupp)

private lemma succProbability_spongeHashCollisionExp_le_block {r c : ℕ} (hr : 0 < r)
    {O : Type} [DecidableEq O] (out : BitString r × BitString c → O) (k : ℕ)
    (A : ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)) :
    Game.succProbability (spongeHashCollisionExp r c out k A) ≤
      Game.succProbability (spongeBlockCollisionExp out (do
        let (m₁, m₂) ← A
        pure (toBlocks r (pad10star r m₁), toBlocks r (pad10star r m₂)))) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  unfold spongeHashCollisionExp spongeBlockCollisionExp
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [OracleComp.interpret_bind, Probability.PMF.monad_bind_eq_bind, PMF.map_bind,
    PMF.map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨m₁, m₂⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hwin : m₁ ≠ m₂ ∧ hash π out (k + 1) m₁ = hash π out (k + 1) m₂
  · have hblk : toBlocks r (pad10star r m₁) ≠ [] ∧ toBlocks r (pad10star r m₂) ≠ [] ∧
        toBlocks r (pad10star r m₁) ≠ toBlocks r (pad10star r m₂) ∧
        out (absorb π (toBlocks r (pad10star r m₁))) =
          out (absorb π (toBlocks r (pad10star r m₂))) := by
      refine ⟨toBlocks_pad10star_ne_nil hr m₁, toBlocks_pad10star_ne_nil hr m₂,
        (toBlocks_pad10star_injective hr).ne hwin.1, ?_⟩
      simpa [hash, hashBlocks_succ] using congrArg List.head? hwin.2
    simp [PMF.map, hwin, hblk]
  · simp [PMF.map, hwin]

/-- General ideal-permutation collision bound for padded bit-string sponge hashing (step after
[KatzLindell2020], Section 7.3.3; leaves source-locator audit open under `#5293`): for any output
projection `out` with fiber cardinality at most `fiberBound` and any randomized adversary `A` whose
post-evaluated execution `withHashAbsorbEval r c A` makes at most `Q` external queries, the
collision probability is at most `2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 * fiberBound / 2 ^ (r + c)`.
-/
theorem succProbability_spongeHashCollisionExp_le {r c : ℕ} (hr : 0 < r)
    {O : Type} [DecidableEq O] (out : BitString r × BitString c → O)
    {fiberBound Q : ℕ} (k : ℕ)
    (hfiber : ∀ o : O, (Finset.univ.filter fun y : BitString r × BitString c => out y = o).card ≤
      fiberBound)
    {A : ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)}
    (hbound : (withHashAbsorbEval r c A).IsQueryBounded Q) :
    Game.succProbability (spongeHashCollisionExp r c out k A) ≤
      (2 * (Q ^ 2 : ℝ≥0)) / (2 ^ c : ℝ≥0) +
        (2 * (Q.choose 2 : ℝ≥0) * (fiberBound : ℝ≥0)) / (2 ^ (r + c) : ℝ≥0) := by
  have hle := (succProbability_spongeHashCollisionExp_le_block hr out k A).trans
    (succProbability_spongeBlockCollisionExp_le out hfiber hbound)
  refine hle.trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    pow_add]

/-- Ideal-permutation collision bound for padded bit-string sponge hashing with `v`-bit prefix
outputs (`prefixBits`, after [KatzLindell2020], Section 7.3.3; step toward `#5293` leaving primary
source-locator audit and `register_result` open): for `0 < r`, `v ≤ r + c`, any `k : ℕ`, and any
randomized adaptive adversary `A` making forward and inverse queries to a uniformly random
permutation on `BitString r × BitString c` whose post-evaluated execution `withHashAbsorbEval r c A`
uses at most `Q` external queries, the collision probability is at most
`2 * Q ^ 2 / 2 ^ c + 2 * Q.choose 2 / 2 ^ v`. -/
theorem succProbability_spongeHashCollisionExp_prefixBits_le {r c v : ℕ} (hr : 0 < r)
    (hv : v ≤ r + c) {Q : ℕ} (k : ℕ)
    {A : ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool)}
    (hbound : (withHashAbsorbEval r c A).IsQueryBounded Q) :
    Game.succProbability (spongeHashCollisionExp r c (prefixBits v hv) k A) ≤
      (2 * (Q ^ 2 : ℝ≥0)) / (2 ^ c : ℝ≥0) + (2 * (Q.choose 2 : ℝ≥0)) / (2 ^ v : ℝ≥0) := by
  have hle := succProbability_spongeHashCollisionExp_le hr (prefixBits v hv) k
    (fiberBound := 2 ^ (r + c - v)) (fun o => (card_filter_prefixBits hv o).le) hbound
  refine hle.trans_eq ?_
  congr 1
  have hpow : (2 ^ (r + c) : ℝ≥0) = (2 ^ v : ℝ≥0) * (2 ^ (r + c - v) : ℝ≥0) := by
    rw [← pow_add, Nat.add_sub_of_le hv]
  have hne : (2 ^ (r + c - v) : ℝ≥0) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ hne]

/-- Asymptotic ideal-permutation collision resistance of the sponge construction (step after
[KatzLindell2020], Section 7.3.3): when the query budget `Q n` is polynomially bounded and both
`1 / 2 ^ c n` and `1 / 2 ^ v n` are `Negligible`, the collision probability of any randomized
adaptive bidirectional adversary family is `Negligible`. -/
theorem negligible_spongeHashCollisionExp_prefixBits
    {r c v k Q : ℕ → ℕ} (hr : ∀ n, 0 < r n) (hv : ∀ n, v n ≤ r n + c n)
    (hQ : PolynomiallyBounded Q)
    (hc : Negligible fun n => (1 / 2 ^ c n : ℝ≥0))
    (hvn : Negligible fun n => (1 / 2 ^ v n : ℝ≥0))
    (A : ∀ n, ProbOracleComp (PermOracleSpec (BitString (r n) × BitString (c n)))
      (List Bool × List Bool))
    (hbound : ∀ n, (withHashAbsorbEval (r n) (c n) (A n)).IsQueryBounded (Q n)) :
    Negligible fun n =>
      Game.succProbability (spongeHashCollisionExp (r n) (c n) (prefixBits (v n) (hv n))
        (k n) (A n)) := by
  have hle : ∀ n, Game.succProbability
      (spongeHashCollisionExp (r n) (c n) (prefixBits (v n) (hv n)) (k n) (A n)) ≤
      (2 * ((Q n) ^ 2 : ℝ≥0)) * (1 / 2 ^ c n : ℝ≥0) +
        (2 * ((Q n).choose 2 : ℝ≥0)) * (1 / 2 ^ v n : ℝ≥0) := by
    intro n
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      succProbability_spongeHashCollisionExp_prefixBits_le (hr n) (hv n) (k n) (hbound n)
  have hpoly : PolynomiallyBounded (fun n => 2 * (Q n) ^ 2) := by fun_prop
  have hpolyCh : PolynomiallyBounded (fun n => 2 * (Q n).choose 2) :=
    (PolynomiallyBounded.const 2).mul hQ.choose_two
  have hc' : Negligible fun n => (2 * ((Q n) ^ 2 : ℝ≥0)) * (1 / 2 ^ c n : ℝ≥0) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc.polynomiallyBounded_mul hpoly
  have hv' : Negligible fun n => (2 * ((Q n).choose 2 : ℝ≥0)) * (1 / 2 ^ v n : ℝ≥0) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hvn.polynomiallyBounded_mul hpolyCh
  negligible using hle

end BitStringSponge

end Cslib.Crypto.Sponge
