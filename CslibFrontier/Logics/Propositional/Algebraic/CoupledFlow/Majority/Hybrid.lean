/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Nat.SubPow
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.PCR
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Semantic
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation

/-!
# Mixed clause exchange on majority-w lifts
-/

@[expose] public section

/-! Mixed proof trees. Only clauses are passed between certificates.
They remain in the bank and can be used without limit. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
variable {w : ℕ} {I J : Type} [Fintype I] {d r : ℕ} {K : Type} [Field K]
  {H : I → Finset J} {F : Set (Pattern I d)}
open Pin
variable {a b : Pin w I d} {P C : Msg w I} {Γ : Set (Msg w I)}

open Classical in
/-- A charge for one publication, excluding its two administrative units. -/
inductive Certificate (H : I → Finset J) (P C : Msg w I) (Γ : Set (Msg w I)) : ℕ → Prop
  | pcr {K : Type} [Field K] {G ls : List (Poly w I K)}
      (input : ∀ f ∈ G, RuleInput H P C Γ f) (proof : PC.IsProof G ls) (one : 1 ∈ ls) :
      Certificate H P C Γ (PC.size ls)
  | semantic {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Raw w I)) (hw : Bottom π)
      (valid : IsSemanticRefutation (Initial H P C Γ) (fun j => {x | (π j).eval x = 0})) :
      Certificate H P C Γ (topProductTerms π).ncard

open Classical in
/-- Raw query paths and falsifying assignments are arbitrary finite sets,
including inconsistent ones. A binary query branches on a single raw bit. -/
inductive Hybrid (w : ℕ) (H : I → Finset J) : Msg w I → Set (Msg w I) → ℕ → Prop
  | stop {P Γ : _} (done : ∅ ∈ Γ) : Hybrid w H P Γ 0
  | query {P Γ s t : _} (v : Raw w I)
      (left : Hybrid w H (insert (v,false) P) Γ s)
      (right : Hybrid w H (insert (v,true) P) Γ t) : Hybrid w H P Γ (s + t + 1)
  | send {P Γ C s t : _} (cert : Certificate H P C Γ t)
      (tail : Hybrid w H P (insert C Γ) s) : Hybrid w H P Γ (t + 2 + s)

variable {s : ℕ}
open Classical in
private theorem decrease {s t : ℕ} {u : ℝ} (le : t ≤ s) (h : 2 * (s : ℝ) < u) :
    2 * (t : ℝ) < u :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num : (0:ℝ) ≤ 2)).trans_lt h
open Classical in
private theorem Certificate.check (cert : Certificate H P C Γ s) (r : ℕ)
    (pos : 0 < w) (hd : scale w * r ≤ d) (hn : 4 * r ≤ Fintype.card I)
    (budget : 2 * (s : ℝ) < Real.exp (rate w (Fintype.card I) r)) :
    ∃ M : Finset (Msg w I), #M ≤ s ∧ ∀ a b, Context H F a b P C Γ r →
      (∀ T ∈ M, Pin.Narrow a r T) → False := by
  cases cert with
  | @pcr K _ G ls input proof one =>
    exact ⟨footprint ls,footprint_bound ls,fun _ _ ctx sm => ctx.pcr input proof one sm⟩
  | semantic π hw valid =>
    exact ⟨∅,Nat.zero_le _,fun _ _ ctx _ => budget.not_ge (ctx.semantic pos hd hn π hw valid)⟩

open Classical in
/-- A single set of footprints works for the entire tree. -/
private theorem Hybrid.tree (proof : Hybrid w H P Γ s) (st : Stable H F)
    (width : ∀ j, #(incidentAt H j) ≤ 3) (pos : 0 < w) (hd : scale w * r ≤ d) (hr : 0 < r)
    (hn : 4 * r ≤ Fintype.card I)
    (budget : 2 * (s : ℝ) < Real.exp (rate w (Fintype.card I) r)) :
    ∃ M : Finset (Msg w I), #M ≤ s ∧ ∀ a : Pin w I d, #a.vars ≤ r →
      (∀ T ∈ M, Pin.Narrow a r T) → (∀ T ∈ Γ, Pin.Narrow a r T) → Respects F a P Γ →
      ∀ b, safe F b → Ext a b → ¬ Hit b P := by
  induction proof with
  | stop done =>
    exact ⟨∅,le_rfl,fun _ _ _ _ val b hb e p =>
      val b hb e p ∅ done ⟨by simp [scope],by simp [Holds]⟩⟩
  | @query P Γ s t v _ _ left right =>
    obtain ⟨L,hl,il⟩ := left (decrease (by omega : s ≤ s + t + 1) budget)
    obtain ⟨R,hr',ir⟩ := right (decrease (by omega : t ≤ s + t + 1) budget)
    refine ⟨insert P (L ∪ R), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hl hr')) _),
      fun a ha sm old val b hb e hit => ?_⟩
    obtain ⟨c, z, sc, ec, step⟩ := choose_query pos st ha
      ((scale_min w r).trans hd) hr e hb hit (sm _ (mem_insert_self _ _)) v
    cases z
    · exact il a ha (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h))) old
        (fun u su eu hu => val u su eu hu.erase) c sc ec step
    · exact ir a ha (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h))) old
        (fun u su eu hu => val u su eu hu.erase) c sc ec step
  | @send P Γ C s t cert _ ih =>
    obtain ⟨W,hw,check⟩ := cert.check (F := F) r pos hd hn
      (decrease (by omega : t ≤ t + 2 + s) budget)
    obtain ⟨A,hA,tail⟩ := ih (decrease (by omega : s ≤ t + 2 + s) budget)
    refine ⟨insert P (insert C (W ∪ A)),?_,fun a ha sm old val => ?_⟩
    · have h₁ := card_insert_le P (insert C (W ∪ A))
      have h₂ := card_insert_le C (W ∪ A)
      have h₃ := card_union_le W A
      omega
    · have hp := sm P (mem_insert_self _ _)
      have hc := sm C (mem_insert_of_mem (mem_insert_self _ _))
      have rest (T) (h : T ∈ W ∪ A) := sm T (mem_insert_of_mem (mem_insert_of_mem h))
      exact tail a ha (fun T h => rest T (mem_union_right _ h))
        (Set.forall_mem_insert.mpr ⟨hc,old⟩)
        (publish st width ((scale_min w r).trans hd) hr ha old val hp hc
          (fun b ctx => check a b ctx (fun T h => rest T (mem_union_left _ h))))

open Classical in
/-- For w ≥ 1 and r ≤ N, pruning pays at least the common exponent. -/
theorem rate_le_prune {N : ℕ} (pos : 0 < w) (np : 0 < N) (cap : r ≤ N) :
    rate w N r ≤ (r:ℝ)^2 / (((2 * bits w * N : ℕ) : ℝ)) := by
  have bp : 0 < bits w := Nat.succ_pos _
  have small : (r:ℝ) / N ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast cap)
  have weaker := pow_le_pow_of_le_one (by positivity) small (show 1 ≤ w from pos)
  rw [pow_one] at weaker
  calc
    _ = (r:ℝ) * ((r:ℝ)/N)^w / (2 * (bits w : ℝ)) := by
      unfold rate mass
      rw [pow_succ,div_pow,mul_comm ((r:ℝ)^w),mul_div_assoc]
    _ ≤ (r:ℝ) * ((r:ℝ)/N) / (2 * (bits w : ℝ)) := by gcongr
    _ = _ := by
      push_cast
      field_simp

open Classical in
/-- Unrestricted chronological clause exchange with unlimited changes
between the two publication modes. -/
theorem hybrid_exp (h : Survives H d) (width : ∀ j, #(incidentAt H j) ≤ 3)
    (pos : 0 < w) (hd : scale w * r ≤ d) (hn : 4 * r ≤ Fintype.card I)
    (tree : Hybrid w H ∅ ∅ s) :
    Real.exp (rate w (Fintype.card I) r) ≤ 2 * s := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have one : 1 ≤ s := by
      cases tree with
      | stop done => exact absurd done (Set.notMem_empty _)
      | query => omega
      | send => omega
    simp only [rate, mass, Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, Real.exp_zero]
    exact_mod_cast (show 1 ≤ 2 * s by omega)
  by_contra! small
  obtain ⟨F,st,he⟩ := saturated h
  obtain ⟨M,card,block⟩ := tree.tree st width pos hd hr hn small
  have room := (scale_min w r).trans hd
  let a : Pin w I d := ⟨∅,by simp,fun _ => false⟩
  have ha : safe F a := by
    have eq : decode (w := w) (I := I) (fun _ => false) = fun _ => false :=
      funext fun _ => maj_const false
    simpa only [safe,base,a,eq,empty] using he
  have size : Pin.amount w I = 2 * bits w * Fintype.card I := by
    simp [Pin.amount,Raw,Literal,Fintype.card_prod]
    ring
  have np : 0 < Fintype.card I := by omega
  let L := 2 * bits w * Fintype.card I
  have lp : Fintype.card I ≤ L := Nat.le_mul_of_pos_left _ (by unfold bits; omega)
  have light : #M*(L-r)^r < L^r := by
    by_cases z : #M = 0
    · rw [z,zero_mul]
      exact pow_pos (by omega) _
    apply Cslib.ForMathlib.Nat.mul_sub_pow_lt_pow_of_mul_log_lt (by omega)
    have lt : (#M:ℝ) < Real.exp ((r:ℝ)^2 / L) := by
      calc
        _ ≤ (s : ℝ) := Nat.cast_le.mpr card
        _ ≤ 2*(s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
        _ < _ := small
        _ ≤ _ := Real.exp_le_exp.mpr (rate_le_prune pos np (by omega))
    have mp : 0 < (#M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    have lpos : 0 < L := by omega
    rwa [← Real.log_lt_iff_lt_exp mp, lt_div_iff₀ (by positivity),mul_comm,pow_two] at lt
  obtain ⟨b,hb,_,limit,thin⟩ := prune pos st hr ha (q := r) (by simp [a]; omega)
    M (by rw [size]; exact light) (by simp [a])
  exact block b limit thin (by simp) (by simp [Respects]) b hb
    ⟨Subset.rfl,fun _ _ => rfl⟩ ⟨by simp [scope],by simp [Holds]⟩

open Classical in
/-- Both certificate modes prove only clauses true under the current assumptions. -/
theorem Certificate.sound (cert : Certificate H P C Γ s) {x : Word w I}
    (cover : Cover H (decode x)) (path : Holds P x) (old : ∀ T ∈ Γ, ¬ Holds T x) :
    ¬ Holds C x := by
  intro hit
  have model : ∀ R ∈ Sources H P C Γ, x ∈ R := by
    rintro _ ⟨R,hR,rfl⟩
    refine ⟨path,hit,?_⟩
    rcases hR with rfl | ⟨j,hj,rfl⟩ | ⟨T,ht,rfl⟩
    · trivial
    · exact cover j hj
    · exact old T ht
  cases cert with
  | @pcr K _ G ls input proof one =>
    obtain ⟨f,hf,ne⟩ := proof.exists_eval_ne_zero one (Literal.toPolyAssignment K x)
    rcases input f hf with hz | ⟨_,R,hR,h⟩
    · exact ne (hz x)
    exact ne (h x (model R hR))
  | semantic π hw valid =>
    apply valid.not_exists_forall_mem
    refine ⟨x, fun R hR => ?_⟩
    obtain ⟨Q,hQ,sub⟩ := hR.1
    exact sub (model Q hQ)
open Classical in
theorem Hybrid.sound (tree : Hybrid w H P Γ s) {x : Word w I}
    (cover : Cover H (decode x)) (path : Holds P x) (old : ∀ T ∈ Γ, ¬ Holds T x) : False := by
  induction tree with
  | stop done => exact old ∅ done (by simp [Holds])
  | @query P Γ s t i _ _ left right =>
    have step : Holds (insert (i,x i) P) x := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      · exact path l hm
    cases h : x i
    · exact left (h ▸ step) old
    · exact right (h ▸ step) old
  | send cert _ ih => exact ih path (Set.forall_mem_insert.mpr ⟨cert.sound cover path old,old⟩)

open Classical in
/-- Completeness by a raw decision tree, as in CoupledFlow.Exchange. -/
private theorem complete (hn : ¬ ∃ x : Word w I, Cover H (decode x)) (P : Msg w I)
    (S : Finset (Raw w I)) (fixed : ∀ i ∉ S, ∃ v, (i, v) ∈ P) :
    ∃ s, Hybrid w H P ∅ s := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    choose x hx using fun i => fixed i (notMem_empty _)
    have nc : ¬ Cover H (decode x) := fun h => hn ⟨x,h⟩
    unfold Cover at nc
    push Not at nc
    obtain ⟨j,hj,bad⟩ := nc
    refine ⟨_,.send (.pcr (K := ℚ) (C := ∅) (G := [1]) (ls := [1]) ?_
      (.mem .nil List.mem_cons_self) List.mem_cons_self) (.stop (Set.mem_insert_self _ _))⟩
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    refine .inr ⟨by simp,_,⟨_,.inr (.inl ⟨j,hj,rfl⟩),rfl⟩,?_⟩
    rintro y ⟨path,_,good⟩
    have eq : y = x := funext fun i => path _ (hx i)
    exact (bad (eq ▸ good)).elim
  | @insert i S _ ih =>
    have step (v : Bool) : ∃ s, Hybrid w H (insert (i,v) P) ∅ s := by
      apply ih
      intro j hj
      by_cases eq : j = i
      · exact ⟨v,by simp [eq]⟩
      obtain ⟨z,hz⟩ := fixed j (by simp [hj,eq])
      exact ⟨z,mem_insert_of_mem hz⟩
    obtain ⟨_,h0⟩ := step false
    obtain ⟨_,h1⟩ := step true
    exact ⟨_,.query i h0 h1⟩
open Classical in
theorem hybrid_iff : (∃ s, Hybrid w H ∅ ∅ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨_,tree⟩ ⟨x,h⟩
    have lift : decode (w := w) (I := I) (fun v => x v.1) = x := funext fun i => maj_const (x i)
    exact tree.sound (x := fun v => x v.1) (by rwa [lift]) (by simp [Holds]) (by simp)
  intro h
  exact complete (fun ⟨x,hx⟩ => h ⟨_,hx⟩) ∅ univ (by simp)

open Classical in
/-- The factor from the base instance size, before scaling the width. -/
theorem size_bound {N d : ℕ} (hd : 0 < d)
    (card : N = 39 * (6000000 * d * (Nat.log 2 (2 * (48 * d + 1)) + 2) + 96 * d)) :
    N ≤ d * (10 ^ 9 * (Nat.log 2 N + 2)) := by
  have logle := Nat.log_mono_right (b := 2) (show 2 * (48 * d + 1) ≤ N by omega)
  have step := Nat.mul_le_mul_left (6000000 * d) (Nat.add_le_add_right logle 2)
  simp only [Nat.mul_assoc,Nat.mul_add] at step card ⊢
  rw [Nat.mul_left_comm d (10 ^ 9)]
  omega

open Classical in
/-- Transfer a linear-in-N width up to the factor L to the common exponent. -/
theorem rate_lower {N q : ℕ} {L : ℝ} (np : 0 < N) (lp : 0 < L)
    (bound : (N : ℝ) ≤ q * L) :
    (N : ℝ) / (2 * (bits w : ℝ) * L ^ (w + 1)) ≤ rate w N q := by
  unfold rate mass
  rw [mul_comm (2 * (bits w : ℝ)), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (N : ℝ), ← pow_succ, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) bound _

open Classical in
/-- For every positive bottom degree, arbitrarily large unsatisfiable coupled flows
with two CG rounds on the base and hard mixed proofs on the (2w + 1)-bit lift. -/
theorem coupled_flow_hybrid (w : ℕ) (pos : 0 < w) (r₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r₀ ≤ Fintype.card I ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧ (∃ s, Hybrid w H ∅ ∅ s) ∧
      ∀ s, Hybrid w H ∅ ∅ s →
        Real.exp ((Fintype.card I : ℝ) /
          (2 * (bits w : ℝ) * ((scale w:ℝ) * 10 ^ 9 *
            ((Nat.log 2 (Fintype.card I) : ℝ) + 2)) ^ (w + 1))) ≤ 2 * s := by
  obtain ⟨q,hq,hrq⟩ : ∃ q, 0 < q ∧ r₀ ≤ q := ⟨max r₀ 1,by simp,by simp⟩
  have ds := scale_min w q
  obtain ⟨I,J,fi,H,card,cub,nc,cg,surv,_⟩ := coupled_flow_barrier (scale w*q) (by omega)
  have hn : q ≤ Fintype.card I := by omega
  refine ⟨I,J,fi,H,hrq.trans hn,cub,nc,cg,hybrid_iff.mpr nc,fun s tree => ?_⟩
  have row (j : J) : #(incidentAt H j) ≤ 3 := by
    rcases (incidentAt H j).eq_empty_or_nonempty with he | he
    · simp [he]
    exact (cub.2.2 _ he).le
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (hybrid_exp surv.survives row pos le_rfl (by omega) tree)
  have sp : 0 < scale w := by unfold scale; omega
  refine rate_lower (hq.trans_le hn) (by positivity) ?_
  have h := size_bound (by omega) card
  rw [Nat.mul_comm (scale w),Nat.mul_assoc q,← Nat.mul_assoc (scale w)] at h
  exact_mod_cast h

end
end Cslib.Logic.PL.CoupledFlow.Majority
