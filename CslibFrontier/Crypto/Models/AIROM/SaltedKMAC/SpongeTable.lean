/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant

/-!
# Lazy Sponge-State Association Table and Evaluation Invariants

Internal helper module defining association-list sponge replay (`lookupTable`), the deterministic
chaining-evaluation program `evalMsgsM`, and their injectivity, query-bound, pure-evaluation, and
`Cslib.memoize` table-membership invariants for
`CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeCollision`.
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability
open scoped NNReal ENNReal Probability

section SpongeTable

variable {Ch Block : Type}

/-- Replay sponge absorption of `bs` inside the `memoize` chaining association list `seen`. -/
@[expose] public def lookupTable [DecidableEq Ch] [DecidableEq Block]
    (seen : List ((Unit ⊕ (Ch × Block)) × Ch)) (bs : List Block) : Option Ch :=
  seen.lookup (Sum.inl ()) >>= bs.foldlM fun s b => seen.lookup (Sum.inr (s, b))

/-- When stored chaining values in `seen` are duplicate-free, `lookupTable seen` is injective. -/
public theorem lookupTable_injective [DecidableEq Ch] [DecidableEq Block]
    {seen : List ((Unit ⊕ (Ch × Block)) × Ch)} (hsnd : (seen.map Prod.snd).Nodup) :
    ∀ {bs₁ bs₂ : List Block} {s : Ch},
      lookupTable seen bs₁ = some s → lookupTable seen bs₂ = some s → bs₁ = bs₂ := by
  have hmem {x : Unit ⊕ (Ch × Block)} {s : Ch} (h : seen.lookup x = some s) : (x, s) ∈ seen := by
    obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp h
    simp [hlist]
  have huniq {x₁ x₂ : Unit ⊕ (Ch × Block)} {s : Ch}
      (h1 : seen.lookup x₁ = some s) (h2 : seen.lookup x₂ = some s) : x₁ = x₂ := by
    have hinj := (List.nodup_map_iff_inj_on (hsnd.of_map Prod.snd)).mp hsnd
    exact congrArg Prod.fst <| hinj (x₁, s) (hmem h1) (x₂, s) (hmem h2) rfl
  have hne_nil (bs : List Block) (b : Block) {s : Ch}
      (h1 : lookupTable seen [] = some s) (h2 : lookupTable seen (bs ++ [b]) = some s) : False := by
    simp only [lookupTable, Option.bind_eq_bind, List.foldlM_append, List.foldlM_cons,
      List.foldlM_nil, bind_pure] at h1 h2
    obtain ⟨_, _, hstep⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨_, _, hlast⟩ := Option.bind_eq_some_iff.mp hstep
    have := huniq h1 hlast
    simp at this
  intro bs₁
  induction bs₁ using List.reverseRecOn with
  | nil =>
    intro bs₂ _ h1 h2
    cases bs₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton bs₂' b₂ => exact (hne_nil bs₂' b₂ h1 h2).elim
  | append_singleton bs₁' b₁ ih =>
    intro bs₂ _ h1 h2
    cases bs₂ using List.reverseRecOn with
    | nil => exact (hne_nil bs₁' b₁ h2 h1).elim
    | append_singleton bs₂' b₂ =>
      simp only [lookupTable, Option.bind_eq_bind, List.foldlM_append, List.foldlM_cons,
        List.foldlM_nil, bind_pure] at h1 h2
      obtain ⟨s0₁, h0₁, hst₁⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨s₁, hl₁, hlast₁⟩ := Option.bind_eq_some_iff.mp hst₁
      obtain ⟨s0₂, h0₂, hst₂⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨s₂, hl₂, hlast₂⟩ := Option.bind_eq_some_iff.mp hst₂
      cases huniq hlast₁ hlast₂
      simp [ih (s := s₁) (by rw [lookupTable, Option.bind_eq_bind, h0₁]; exact hl₁)
        (by rw [lookupTable, Option.bind_eq_bind, h0₂]; exact hl₂)]

/-- Oracle program evaluating `absorbList` on a list of block sequences. -/
@[expose] public def evalMsgsM :
    List (List Block) → OracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) (List Ch)
  | [] => pure []
  | bs :: bss => do
    let s₀ ← OracleComp.query (Sum.inl ())
    (bs :: bss).mapM fun l => l.foldlM (fun s b => OracleComp.query (Sum.inr (s, b))) s₀

/-- `evalMsgsM bss` makes at most `bss.length * L + 1` chaining-oracle queries. -/
public theorem isQueryBounded_evalMsgsM {L : ℕ} (bss : List (List Block))
    (hlen : ∀ bs ∈ bss, bs.length ≤ L) :
    OracleComp.IsQueryBounded (evalMsgsM (Ch := Ch) bss) (bss.length * L + 1) := by
  have hfold : ∀ (s : Ch) (bs : List Block),
      OracleComp.IsQueryBounded
        (bs.foldlM (fun st b => OracleComp.query (spec := fun _ : Unit ⊕ (Ch × Block) => Ch)
          (Sum.inr (st, b))) s) bs.length := by
    intro s bs
    induction bs generalizing s with
    | nil => exact .pure s 0
    | cons b bs ih =>
      simp only [List.foldlM_cons, List.length_cons]
      exact ((OracleComp.IsCostBounded.query (Sum.inr (s, b))).bind fun s' => ih s').mono
        (by rw [Nat.add_comm])
  have hmap : ∀ (s₀ : Ch) (ls : List (List Block)), (∀ l ∈ ls, l.length ≤ L) →
      OracleComp.IsQueryBounded
        (ls.mapM fun l => l.foldlM (fun st b =>
          OracleComp.query (spec := fun _ : Unit ⊕ (Ch × Block) => Ch) (Sum.inr (st, b))) s₀)
        (ls.length * L) := by
    intro s₀ ls
    induction ls with
    | nil =>
      intro _
      simp only [List.mapM_nil, List.length_nil, zero_mul]
      exact .pure [] 0
    | cons l ls ih =>
      intro hl
      simp only [List.mapM_cons, List.length_cons]
      exact (((hfold s₀ l).mono (hl l List.mem_cons_self)).bind fun s =>
        (ih fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')).bind fun ss =>
          .pure (s :: ss) 0).mono (by rw [Nat.add_mul, one_mul, Nat.add_zero, Nat.add_comm])
  cases bss with
  | nil => exact .pure [] _
  | cons bs rest =>
    simp only [evalMsgsM]
    exact ((OracleComp.IsCostBounded.query (Sum.inl ())).bind
      fun s₀ => hmap s₀ (bs :: rest) hlen).mono (by rw [Nat.add_comm])

/-- Pure evaluation of `evalMsgsM bss` against `fCh` computes `bss.map (absorbList fCh)`. -/
public theorem evalPure_evalMsgsM (fCh : Unit ⊕ (Ch × Block) → Ch) (bss : List (List Block)) :
    OracleComp.evalPure fCh (evalMsgsM bss) = bss.map (absorbList fCh) := by
  cases bss with
  | nil => rfl
  | cons bs rest => simp [evalMsgsM, absorbList]

private theorem foldlM_lookup_mono [DecidableEq Ch] [DecidableEq Block]
    {t₁ t₂ : List ((Unit ⊕ (Ch × Block)) × Ch)}
    (hsub : ∀ k v, t₁.lookup k = some v → t₂.lookup k = some v) :
    ∀ (bs : List Block) (a r : Ch),
      bs.foldlM (fun s b => t₁.lookup (Sum.inr (s, b))) a = some r →
      bs.foldlM (fun s b => t₂.lookup (Sum.inr (s, b))) a = some r
  | [], _, _, h => h
  | b :: bs, a, r, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a', ha', hr⟩ := h
    exact ⟨a', hsub _ _ ha', foldlM_lookup_mono hsub bs a' r hr⟩

private theorem foldlM_mem_table [DecidableEq Ch] [DecidableEq Block] [Fintype Ch] [Nonempty Ch] :
    ∀ (bs : List Block) (s : Ch) (tr tr' : List ((Unit ⊕ (Ch × Block)) × Ch)) (sf : Ch),
      (sf, tr') ∈ ((OracleComp.interpret
        (memoize fun _ : Unit ⊕ (Ch × Block) => PMF.uniformOfFintype Ch)
        (bs.foldlM (fun st b => OracleComp.query (Sum.inr (st, b))) s)).run tr).support →
      bs.foldlM (fun st b => tr'.lookup (Sum.inr (st, b))) s = some sf
  | [], _, _, _, _, hm => by
    simp only [List.foldlM_nil, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    simp [hm.1]
  | b :: bs, s, tr, tr', sf, hm => by
    let dist : Unit ⊕ (Ch × Block) → PMF Ch := fun _ => PMF.uniformOfFintype Ch
    simp only [List.foldlM_cons, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨s', tr₁⟩, h1, h2⟩ := hm
    have hlk := (RandomOracle.mem_support_run_memoize_lookup dist _ h2).1 _ _
      (RandomOracle.mem_support_memoize_lookup dist (Sum.inr (s, b)) h1).1
    simpa only [List.foldlM_cons, Option.bind_eq_bind, hlk, Option.bind_some] using
      foldlM_mem_table bs s' tr₁ tr' sf h2

/-- Every output produced by running `evalMsgsM bss` under `Cslib.memoize` matches `lookupTable` on
the final association list. -/
public theorem evalMsgsM_mem_table [DecidableEq Ch] [DecidableEq Block] [Fintype Ch] [Nonempty Ch]
    (bss : List (List Block)) {ss : List Ch} {seen : List ((Unit ⊕ (Ch × Block)) × Ch)}
    (hmem : (ss, seen) ∈ ((OracleComp.interpret
      (memoize fun _ : Unit ⊕ (Ch × Block) => PMF.uniformOfFintype Ch) (evalMsgsM bss)).run
        []).support) :
    ss.length = bss.length ∧ ∀ p ∈ bss.zip ss, lookupTable seen p.1 = some p.2 := by
  let dist : Unit ⊕ (Ch × Block) → PMF Ch := fun _ => PMF.uniformOfFintype Ch
  have hmap : ∀ (s₀ : Ch) (ls : List (List Block)) (tr tr' : List ((Unit ⊕ (Ch × Block)) × Ch))
      (ts : List Ch),
      (ts, tr') ∈ ((OracleComp.interpret (memoize dist)
        (ls.mapM fun l => l.foldlM (fun st b => OracleComp.query (Sum.inr (st, b))) s₀)).run
          tr).support →
      ts.length = ls.length ∧
        ∀ p ∈ ls.zip ts, p.1.foldlM (fun st b => tr'.lookup (Sum.inr (st, b))) s₀ = some p.2 := by
    intro s₀ ls
    induction ls with
    | nil =>
      intro tr tr' ts hm
      simp only [List.mapM_nil, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      simp [hm.1]
    | cons l ls ih =>
      intro tr tr' ts hm
      simp only [List.mapM_cons, OracleComp.interpret_bind, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff, OracleComp.interpret_pure,
        StateT.run_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨sf, tm⟩, h1, ⟨ss', t1⟩, h2a, rfl, rfl⟩ := hm
      obtain ⟨hlen, htail⟩ := ih tm tr' ss' h2a
      refine ⟨by simp [hlen], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact foldlM_lookup_mono (RandomOracle.mem_support_run_memoize_lookup dist _ h2a).1 l s₀ sf
          (foldlM_mem_table l s₀ tr tm sf h1)
      · exact htail p hp'
  cases bss with
  | nil =>
    simp only [evalMsgsM, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    simp [hmem.1]
  | cons bs rest =>
    simp only [evalMsgsM, OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨s₀, tm⟩, h1, h2⟩ := hmem
    obtain ⟨hlen, htail⟩ := hmap s₀ (bs :: rest) tm seen ss h2
    have hl0 := (RandomOracle.mem_support_run_memoize_lookup dist _ h2).1 _ _
      (RandomOracle.mem_support_memoize_lookup dist (Sum.inl ()) h1).1
    exact ⟨hlen, fun p hp => by
      simpa only [lookupTable, Option.bind_eq_bind, hl0, Option.bind_some] using htail p hp⟩

end SpongeTable

end Cslib.Crypto.AIROM.SaltedKMAC
