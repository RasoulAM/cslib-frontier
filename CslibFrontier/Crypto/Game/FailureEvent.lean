/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind

/-!
# Counter-dependent failure-event bounds

Invariant-guarded, counter-dependent failure-event lemmas (FEL) bounding the probability that an
adaptive stateful oracle execution ends in a `bad` state by a sum `∑ i ∈ Finset.Ico _ _, f i` of
per-step failure budgets `f : ℕ → ℝ≥0∞`.

Unlike the constant-rate and linear-rate bounds in `CslibFrontier.Languages.Probabilistic.UntilBad`
and `UntilBad.ChooseTwo`, both theorems carry an arbitrary state invariant `inv : σ → Prop` and an
arbitrary counter-indexed budget `f : ℕ → ℝ≥0∞`:

* `toOuterMeasure_runWith_bad_le_sum_Ico` handles **self-guarded** handlers against an unbounded
  `ProbOracleComp` adversary. Each query from a good invariant state either cannot fail and does
  not decrease `cnt`, or requires `cnt s < q`, fails with probability at most `f (cnt s)`, and
  strictly advances `cnt` on every non-bad outcome. No monotonicity of `f` or absorption of `bad`
  is needed.
* `toOuterMeasure_bad_le_sum_Ico_of_isCostBounded` handles **externally cost-bounded** `OracleComp`
  programs under a hard counter cap `cnt s + n ≤ M`, when `f` is monotone on `Set.Iio M` and each
  query `q` grows `cnt` by at most `cost q` (so cache hits or zero-cost private samples need not
  advance `cnt`).

This module is library infrastructure with no new definitions or cited theorem endpoints.

## Main results

* `Cslib.Crypto.Game.toOuterMeasure_runWith_bad_le_sum_Ico`: self-guarded counter-dependent
  failure-event bound for unbounded `ProbOracleComp.runWith` executions.
* `Cslib.Crypto.Game.toOuterMeasure_bad_le_sum_Ico_of_isCostBounded`: invariant- and cap-guarded
  counter-dependent failure-event bound for `OracleComp.IsCostBounded` executions.
-/

public section

namespace Cslib.Crypto.Game

open scoped ENNReal

/-- **Self-guarded counter-dependent failure-event lemma.** Suppose from every state `s` satisfying
`inv s` and `¬ bad s`, each oracle query is either safe (never turns bad, preserves `inv`, and
does not decrease `cnt`) or active (only possible while `cnt s < q`, turns bad with probability at
most `f (cnt s)`, and on every non-bad supported outcome preserves `inv` and increases `cnt` by at
least `1`). Then any unbounded `ProbOracleComp` starting from `s` ends in a `bad` state with
probability at most `∑ i ∈ Finset.Ico (cnt s) q, f i`. -/
-- game-spelling: exempt[ennreal-in-signature] (PMF.toOuterMeasure bound; allows ⊤ step budget)
theorem toOuterMeasure_runWith_bad_le_sum_Ico {Query σ α : Type} {spec : Query → Type}
    {handler : (req : Query) → StateT σ PMF (spec req)}
    (inv bad : σ → Prop) (cnt : σ → ℕ) (q : ℕ) (f : ℕ → ℝ≥0∞)
    (hstep : ∀ req s, inv s → ¬ bad s →
      (∀ z ∈ (handler req s).support, ¬ bad z.2 ∧ inv z.2 ∧ cnt s ≤ cnt z.2) ∨
      (cnt s < q ∧
        (handler req s).toOuterMeasure {z | bad z.2} ≤ f (cnt s) ∧
        ∀ z ∈ (handler req s).support, ¬ bad z.2 → inv z.2 ∧ cnt s + 1 ≤ cnt z.2))
    (prog : ProbOracleComp spec α) {s : σ} (hinv : inv s) (hnb : ¬ bad s) :
    (ProbOracleComp.runWith handler prog s).toOuterMeasure {z | bad z.2} ≤
      ∑ i ∈ Finset.Ico (cnt s) q, f i := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show (a, s) ∉ {z : α × σ | bad z.2} from hnb)]
    exact zero_le
  | sample_bind _ _ ih =>
    rw [ProbOracleComp.runWith_sample_bind]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun i => ih i hinv hnb
  | query_bind req cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hstep req s hinv hnb with hsafe | ⟨hlt, hbad, hnext⟩
    · refine (Probability.PMF.toOuterMeasure_bind_le_add (handler req s) _ ∅ _
        (∑ i ∈ Finset.Ico (cnt s) q, f i) fun z hz _ => ?_).trans_eq (by simp)
      obtain ⟨hnb', hinv', hcnt'⟩ := hsafe z hz
      exact (ih z.1 hinv' hnb').trans
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hcnt'))
    · refine (Probability.PMF.toOuterMeasure_bind_le_add (handler req s) _ {z | bad z.2} _
        (∑ i ∈ Finset.Ico (cnt s + 1) q, f i) fun z hz hnb' => ?_).trans ?_
      · obtain ⟨hinv', hcnt'⟩ := hnext z hz hnb'
        exact (ih z.1 hinv' hnb').trans
          (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hcnt'))
      · exact (add_le_add hbad le_rfl).trans_eq (Finset.sum_eq_sum_Ico_succ_bot hlt f).symm

/-- **Cost-bounded, cap-guarded counter-dependent failure-event lemma.** Let `f : ℕ → ℝ≥0∞` be
monotone on `Set.Iio M`. Suppose that whenever `inv s`, `¬ bad s`, and `cnt s + cost q ≤ M`, a
call `q` turns bad with probability at most `∑ i ∈ Finset.Ico (cnt s) (cnt s + cost q), f i`, and
every non-bad supported outcome preserves `inv` and satisfies `cnt z.2 ≤ cnt s + cost q`. Then any
program with `OracleComp.IsCostBounded cost prog n` starting from `s` with `cnt s + n ≤ M` ends in
a `bad` state with probability at most `∑ i ∈ Finset.Ico (cnt s) (cnt s + n), f i`. -/
-- game-spelling: exempt[ennreal-in-signature] (PMF.toOuterMeasure bound; allows ⊤ step budget)
theorem toOuterMeasure_bad_le_sum_Ico_of_isCostBounded {ι σ α : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)}
    (cost : ι → ℕ) (inv bad : σ → Prop) (cnt : σ → ℕ) (M : ℕ) (f : ℕ → ℝ≥0∞)
    (hf : MonotoneOn f (Set.Iio M))
    (hstep : ∀ q s, inv s → ¬ bad s → cnt s + cost q ≤ M →
      (handler q s).toOuterMeasure {z | bad z.2} ≤
        ∑ i ∈ Finset.Ico (cnt s) (cnt s + cost q), f i)
    (hgrow : ∀ q s, inv s → ¬ bad s → cnt s + cost q ≤ M →
      ∀ z ∈ (handler q s).support, ¬ bad z.2 → inv z.2 ∧ cnt z.2 ≤ cnt s + cost q)
    {prog : OracleComp spec α} {n : ℕ} (hn : OracleComp.IsCostBounded cost prog n)
    {s : σ} (hinv : inv s) (hnb : ¬ bad s) (hcap : cnt s + n ≤ M) :
    ((OracleComp.interpret handler prog).run s).toOuterMeasure {z | bad z.2} ≤
      ∑ i ∈ Finset.Ico (cnt s) (cnt s + n), f i := by
  induction hn generalizing s with
  | pure a n =>
    rw [OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show (a, s) ∉ {z : α × σ | bad z.2} from hnb)]
    exact zero_le
  | liftBind q cont a _ ih =>
    have hq : cnt s + cost q ≤ M := by omega
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      Probability.PMF.monad_bind_eq_bind]
    refine (Probability.PMF.toOuterMeasure_bind_le_add (handler q s) _ {z | bad z.2} _
      (∑ i ∈ Finset.Ico (cnt s + cost q) (cnt s + cost q + a), f i)
      fun z hz hnb' => ?_).trans ?_
    · obtain ⟨hinv', hcnt'⟩ := hgrow q s hinv hnb hq z hz hnb'
      refine (ih z.1 hinv' hnb' (by omega)).trans ?_
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      refine Finset.sum_le_sum fun j hj => ?_
      have hja : j < a := Finset.mem_range.mp hj
      exact hf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by omega)
    · refine (add_le_add (hstep q s hinv hnb hq) le_rfl).trans_eq ?_
      rw [Finset.sum_Ico_consecutive f (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        Nat.add_right_comm, Nat.add_assoc]

-- Boundary witness (self-guarded): `q = 0` yields bound `0` even with `f = fun _ => ⊤`.
private example (prog : ProbOracleComp (fun _ : Unit => Unit) Unit) :
    (ProbOracleComp.runWith (fun _ (s : ℕ × Bool) => PMF.pure ((), (s.1 + 2, s.2)))
      prog (0, false)).toOuterMeasure {z | z.2.2 = true} ≤ 0 := by
  simpa using toOuterMeasure_runWith_bad_le_sum_Ico (fun _ => True) (fun s : ℕ × Bool => s.2 = true)
    Prod.fst 0 (fun _ => ⊤)
    (fun _ s _ hnb => Or.inl fun _ hz => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨hnb, trivial, Nat.le_add_right _ _⟩)
    prog trivial Bool.false_ne_true

-- Boundary witness (self-guarded): active branch allows a non-monotone `f` and a counter jump of 2.
private example (prog : ProbOracleComp (fun _ : Unit => Unit) Unit) :
    let h : Unit → StateT (ℕ × Bool) PMF Unit := fun _ s =>
      if s.1 < 2 then PMF.pure ((), (s.1 + 2, s.2)) else PMF.pure ((), s)
    let f : ℕ → ℝ≥0∞ := fun i => if i = 0 then 1 else 0
    (ProbOracleComp.runWith h prog (0, false)).toOuterMeasure {z | z.2.2 = true} ≤
      ∑ i ∈ Finset.Ico 0 2, f i :=
  toOuterMeasure_runWith_bad_le_sum_Ico (fun _ => True) (fun s : ℕ × Bool => s.2 = true)
    Prod.fst 2 (fun i => if i = 0 then 1 else 0)
    (fun _ s _ hnb => by
      by_cases hlt : s.1 < 2
      · refine Or.inr ⟨hlt, ?_, fun _ hz _ => ?_⟩
        · simp [hlt, hnb]
        · simp only [hlt, ↓reduceIte, PMF.mem_support_pure_iff] at hz
          subst hz
          refine ⟨trivial, ?_⟩
          dsimp only
          omega
      · exact Or.inl fun _ hz => by
          simp only [hlt, ↓reduceIte, PMF.mem_support_pure_iff] at hz
          exact hz ▸ ⟨hnb, trivial, le_rfl⟩)
    prog trivial Bool.false_ne_true

-- Boundary witness (cost-bounded): zero-cost call at `M = 0`, `n = 0` with `f = fun _ => ⊤`.
private example :
    let h : Unit → StateT Bool PMF Unit := fun _ s => PMF.pure ((), s)
    ((OracleComp.interpret h
      (OracleComp.query () : OracleComp (fun _ : Unit => Unit) Unit)).run false).toOuterMeasure
        {z | z.2 = true} ≤ 0 := by
  intro h
  have hbd : OracleComp.IsCostBounded (fun _ : Unit => 0)
      (OracleComp.query () >>= fun u => (pure u : OracleComp (fun _ : Unit => Unit) Unit)) 0 :=
    OracleComp.IsCostBounded.liftBind () pure 0 fun u => .pure u 0
  rw [bind_pure] at hbd
  simpa using toOuterMeasure_bad_le_sum_Ico_of_isCostBounded (handler := h) (fun _ => 0)
    (fun _ => True) (fun s : Bool => s = true) (fun _ => 0) 0 (fun _ => ⊤) monotoneOn_const
    (fun _ s _ hnb _ => by simp [h, hnb])
    (fun _ _ _ _ _ _ hz _ => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨trivial, le_rfl⟩)
    hbd trivial Bool.false_ne_true le_rfl

end Cslib.Crypto.Game
