/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.ProgramLaw
import CslibFrontier.GameTheory.Debate.SAT.InvariantTargets
import CslibFrontier.GameTheory.Extensive.MappedNash

/-!
# Equilibrium with matching program distributions

This step toward the perfect recall theorem on p. 17 assumes a graph with both
boundary estimates. The same equilibrium works for all targets.

We use the finite game of pure choices at contexts on terminal paths, with each strategy
replaced by its notebook average. Lifting a swap of an experience to a terminal path makes
the average invariant. Perfect recall realizes mixtures, and independence factors each
terminal probability. Against invariant opponents the notebook preserves the program law
and hence the payoff, so the equilibrium resists every behavioral deviation.

The joint theorem supplies the graph and discharges both boundary assumptions.

## Main definitions

* `targetMean`

## Main results

* `targetMean_eq`
* `exists_isBehaviorNash_targetLaw_eq`

## References

* [HeckettCostaWaldchen2026, Section 4, p. 17 and Section 4.6, pp. 23 to 24]
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL Finset

noncomputable section

variable {κ ι Msg Str : Type} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

private theorem sum_progLaw (T : GameTree N ι Msg Str) (A : Terminal T → Transcripts N Msg)
    (β : ∀ j : ι, Strategy N Msg Str j) (f : ProgTranscript Msg → ℝ)
    (S : Finset (ProgTranscript Msg)) (h : ∀ z, (A z).prog ∈ S) :
    (∑ z : Terminal T, terminalProbBehavior (fun j => (β j).val) z * f (A z).prog) =
      ∑ p ∈ S, progLaw T A β p * f p := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun z => (A z).prog) (t := S) (fun z _ => h z)]
  refine sum_congr rfl fun p _ => ?_
  rw [progLaw, ← sum_filter, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [show (A z).prog = p from (mem_filter.mp hz).2]

section

variable {ι Msg Str : Type} {N : ℕ}
  (P : Protocol ι Msg Str) (F : CNF (Fin N)) (β : ∀ j : ι, Strategy N Msg Str j)

/-- Expected score of the program in a fixed target subtree. -/
@[expose] def targetMean (l : Lit N) (f : ProgTranscript Msg → ℝ) :=
  ∑ z : Terminal (P.treeFrom F P.depth (rootState (some l))),
    terminalProbBehavior (fun j => (β j).val) z *
      f (P.finalFrom F P.depth (rootState (some l)) z).prog

/-- Matching program laws give matching expectations for any program score. -/
theorem targetMean_eq (l l' : Lit N) (h : targetLaw P F β l = targetLaw P F β l')
    (f : ProgTranscript Msg → ℝ) : targetMean P F β l f = targetMean P F β l' f := by
  classical
  let out (k : Lit N) (z : Terminal (P.treeFrom F P.depth (rootState (some k)))) :=
    (P.finalFrom F P.depth (rootState (some k)) z).prog
  let S := univ.image (out l) ∪ univ.image (out l')
  have he (k : Lit N) (hk : univ.image (out k) ⊆ S) :
      targetMean P F β k f = ∑ p ∈ S, targetLaw P F β k p * f p := by
    exact sum_progLaw _ (P.finalFrom F P.depth (rootState (some k))) β f S
      (fun z => hk (mem_image_of_mem _ (mem_univ z)))
  rw [he l subset_union_left, he l' subset_union_right, h]

-- Reports form the image law even for a target of zero user mass. No root weight
-- enters this sum, and the missing value is one of its possible outcomes.
open Classical in
example (l : Lit N) (r : Option ℝ) :
    let out := P.finalFrom F P.depth (rootState (some l))
    P.reportProb F (fun j => (β j).val) l r =
      ∑ p ∈ univ.image (fun z => (out z).prog), if P.reportAt p = r then targetLaw P F β l p
        else 0 := by
  intro out
  simpa only [Protocol.reportProb, targetLaw, mul_ite, mul_one, mul_zero] using
    sum_progLaw _ out β (fun p => if P.reportAt p = r then 1 else 0)
      (univ.image fun z => (out z).prog) (fun z => mem_image_of_mem _ (mem_univ z))

end

private theorem program_eval (P : Protocol ι Msg Str) (F : CNF (Fin N)) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u)
    (β γ : ∀ j : ι, Strategy N Msg Str j)
    (h : progLaw (P.game F hq hq' hu) (P.final F hq hq' hu) β =
      progLaw (P.game F hq hq' hu) (P.final F hq hq' hu) γ) (j : ι) :
    (P.game F hq hq' hu).evalBehavior (fun i => (β i).val) j =
      (P.game F hq hq' hu).evalBehavior (fun i => (γ i).val) j := by
  classical
  let A := fun z => (P.final F hq hq' hu z).prog
  let S := univ.image A
  have hp (z : Terminal (P.game F hq hq' hu)) : z.payoff = P.payment (1 + P.depth) (A z) := by
    cases z with
    | chance o sub =>
      erw [Terminal.payoff_chance]
      exact P.payoff_finalFrom F _ _ _ (by cases o <;> rfl) sub
  have he (σ : ∀ i : ι, Strategy N Msg Str i) :
      (P.game F hq hq' hu).evalBehavior (fun i => (σ i).val) j =
        ∑ p ∈ S, progLaw (P.game F hq hq' hu) (P.final F hq hq' hu) σ p *
          P.payment (1 + P.depth) p j := by
    rw [ExtensiveTree.evalBehavior_eq_sum_terminal]
    simp_rw [hp]
    exact sum_progLaw _ (P.final F hq hq' hu) σ (fun p => P.payment (1 + P.depth) p j)
      S (fun z => mem_image_of_mem A (mem_univ z))
  rw [he, he, h]

variable {j : ι}

private theorem seen_swap (e : History N Msg Str j) (f : Fin N → Bool) :
    (e.map (swapChoice f)).flatMap seen = e.flatMap seen := by
  rw [List.flatMap_map]
  congr 1
  funext p
  have ht : Prod.fst ∘ swapLit f = Prod.fst := funext (swapLit_fst f)
  rcases p with ⟨⟨_ | ⟨_, _⟩, _, _⟩, a⟩ <;>
    simp only [seen, swapChoice, List.map_map, ht]
  rw [swapLit_fst f (a : Lit N)]

private theorem twice (e : History N Msg Str j) (f g : Fin N → Bool) :
    (e.map (swapChoice f)).map (swapChoice g) = e.map (swapChoice (f + g)) := by
  have ht : swapLit g ∘ swapLit f = swapLit (f + g) := by
    funext ⟨i, b⟩
    simp only [Function.comp_apply, swapLit, Pi.add_apply]
    cases f i <;> cases hg : g i <;> cases b <;> simp [hg] <;> rfl
  rw [List.map_map]
  apply List.map_congr_left
  have hx (xs : List (Lit N)) :
      (xs.map (swapLit f)).map (swapLit g) = xs.map (swapLit (f + g)) := by
    rw [List.map_map, ht]
  rintro ⟨⟨_ | ⟨S, hs⟩, note, xs⟩, a⟩ _
  · exact congrArg₂ (fun ys l => (⟨⟨.argument, note, ys⟩, l⟩ :
      Choice (fun _ : ι => Context N Msg Str) (Act N Msg Str ι) j)) (hx xs) (congrFun ht a)
  · exact congrArg (fun ys => (⟨⟨.message S hs, note, ys⟩, a⟩ :
      Choice (fun _ : ι => Context N Msg Str) (Act N Msg Str ι) j)) (hx xs)

private theorem shift_mean (e : History N Msg Str j)
    (f : swapGroup G r (e.flatMap seen).toFinset) (σ : Strategy N Msg Str j) :
    swapMean G r (e.flatMap seen).toFinset
      (fun g => realize σ ((e.map (swapChoice (extendBits f.val))).map (swapChoice g))) =
    swapMean G r (e.flatMap seen).toFinset
      (fun g => realize σ (e.map (swapChoice g))) := by
  unfold swapMean
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft f) _ _ fun g => ?_
  dsimp only
  rw [twice]
  apply congrArg (realize σ)
  apply map_swapChoice_congr
  intro i hi
  simp only [Pi.add_apply, extendBits, hi, dite_true]
  rfl

variable [Fintype κ] [DecidableEq ι] {P : Protocol ι Msg Str} {q : ℝ} {u : Lit N → ℝ}
  (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : IsMixedStrategy u)
  (hr : 1 ≤ r)
  (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
  (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
  (hs : ∀ z : Terminal (P.game (parityCNF G true) hq hq' hu),
    100 * (P.final (parityCNF G true) hq hq' hu z).args.length ≤ N)
  (he : ∀ i, u (i, true) = u (i, false))
  (hp : ∀ j, ExtensiveTree.PerfectRecall (P.game (parityCNF G true) hq hq' hu) j)

omit [DecidableEq ι] in
include hs in
private theorem short_vars (z : Terminal (P.game (parityCNF G true) hq hq' hu)) :
    100 * #(pathVars (P.final (parityCNF G true) hq hq' hu z)) ≤ N := by
  have hc := List.toFinset_card_le
    ((P.final (parityCNF G true) hq hq' hu z).args.map Prod.fst)
  rw [List.length_map] at hc
  exact (Nat.mul_le_mul_left 100 hc).trans (hs z)

include hr h2 hs he in
private theorem swap_reachable {e : History N Msg Str j}
    (h : Reachable (P.game (parityCNF G true) hq hq' hu) e)
    (f : swapGroup G r (e.flatMap seen).toFinset) :
    Reachable (P.game (parityCNF G true) hq hq' hu)
      (e.map (swapChoice (extendBits f.val))) := by
  obtain ⟨z, l, hl⟩ := h
  have hsub : (e.flatMap seen).toFinset ⊆ ((z.seq j).flatMap seen).toFinset := by
    rw [← hl, List.flatMap_append, List.toFinset_append]
    exact subset_union_left
  have hW := hsub.trans (seen_subset_final P _ hq hq' hu z j)
  obtain ⟨g, hg⟩ := restrictSwap_surjective h2 (short_vars hq hq' hu hs z) hW f
  obtain ⟨y, _, _, _, _, hy⟩ := swap_branch (P := P) hq hq' hu hr he z g
  refine ⟨y, l.map (swapChoice (extendBits g.val)), ?_⟩
  rw [hy, ← hl, List.map_append]
  congr 1
  apply map_swapChoice_congr
  intro i hi
  simp only [extendBits, hi, hW hi, dite_true]
  exact (congrArg (fun a => a.val ⟨i, hi⟩) hg).symm

include hr h2 hs he hp in
private theorem projected (σ : Strategy N Msg Str j) :
    let T := P.game (parityCNF G true) hq hq' hu
    ∃ R : Strategy N Msg Str j, Notebook G r T σ R ∧ Invariant G r T R ∧
      ∀ e : History N Msg Str j, Reachable T e →
        realize R e = swapMean G r (e.flatMap seen).toFinset
          (fun g => realize σ (e.map (swapChoice g))) := by
  have hseen (z : Terminal (P.game (parityCNF G true) hq hq' hu)) :
      100 * #((z.seq j).flatMap seen).toFinset ≤ N :=
    (Nat.mul_le_mul_left 100 (card_le_card (seen_subset_final P _ hq hq' hu z j))).trans
      (short_vars hq hq' hu hs z)
  obtain ⟨R, hR, hav⟩ := notebook_average (P := P) hq hq' hu h2 j hseen (hp j) σ
  refine ⟨R, hR, ?_, hav⟩
  intro e h f
  have h' := swap_reachable (P := P) hq hq' hu hr h2 hs he h f
  rw [hav _ h', hav e h]
  rw [seen_swap]
  exact shift_mean e f σ

include hr h2 hs he in
private theorem map_mix {S : Type} [Fintype S] (R : Strategy N Msg Str j →
    Strategy N Msg Str j)
    (hR : ∀ σ e, Reachable (P.game (parityCNF G true) hq hq' hu) e →
      realize (R σ) e = swapMean G r (e.flatMap seen).toFinset
        (fun g => realize σ (e.map (swapChoice g))))
    (σ : Strategy N Msg Str j) (w : S → ℝ) (a : S → Strategy N Msg Str j)
    (hm : (P.game (parityCNF G true) hq hq' hu).RealizesMixture σ w a) :
    (P.game (parityCNF G true) hq hq' hu).RealizesMixture (R σ) w (fun s => R (a s)) := by
  intro e h
  change realize (R σ) e = ∑ s, w s * realize (R (a s)) e
  simp only [hR _ e h, swapMean]
  have hf := fun f => hm _ (swap_reachable (P := P) hq hq' hu hr h2 hs he h f)
  simp only [realize, hf]
  rw [sum_comm, Finset.sum_div]
  exact sum_congr rfl fun s _ => by rw [← mul_sum, mul_div_assoc]

include hr h1 h2 hs he hp in
/-- If every player has perfect recall in this game and users are even-handed, one
behavioral Nash equilibrium matches the final program laws in the two target subtrees of
every variable under the following bounds.
The positive cutoff `r` excludes singleton boundaries through size `r` and requires
at least one percent expansion for sizes above `r` through `2 * r`. All paths, including
training paths, may have up to `N / 100` arguments, counting a target when present. -/
theorem exists_isBehaviorNash_targetLaw_eq :
    ∃ β : ∀ j : ι, Strategy N Msg Str j,
      (P.game (parityCNF G true) hq hq' hu).IsBehaviorNash (fun j => (β j).val) ∧
      ∀ i : Fin N, targetLaw P (parityCNF G true) β (i, true) =
        targetLaw P (parityCNF G true) β (i, false) := by
  have hv : Nonempty (Fin N) := by
    by_contra! hem
    have ht := hu.sum_eq_one
    simp at ht
  have := nonempty_act (N := N) (Msg := Msg) (Str := Str) (ι := ι)
  let T := P.game (parityCNF G true) hq hq' hu
  choose R hn hi ha using fun (j : ι) (σ : Strategy N Msg Str j) =>
    projected (P := P) hq hq' hu hr h2 hs he hp σ
  have hpay (β : ∀ j, Strategy N Msg Str j) (j : ι) (σ : Strategy N Msg Str j) :
      T.evalBehavior (Function.update (fun i => (R i (β i)).val) j σ.val) j ≤
        T.evalBehavior (Function.update (fun i => (R i (β i)).val) j (R j σ).val) j := by
    have h := notebook_program (P := P) hq hq' hu hr h2 (short_vars hq hq' hu hs) he
      (fun i => R i (β i)) j (fun i _ => hi i (β i)) σ _ (hn j σ)
    have hv (a : Strategy N Msg Str j) :
        (fun i => (Function.update (fun i => R i (β i)) j a i).val) =
          Function.update (fun i => (R i (β i)).val) j a.val :=
      funext fun i => Function.apply_update (fun _ x => x.val) (fun i => R i (β i)) j a i
    simpa only [hv] using (program_eval P _ hq hq' hu _ _ h j).le
  obtain ⟨β, hβ⟩ := exists_isBehaviorNash_map hp R (fun j _ σ w a _ =>
    map_mix (P := P) hq hq' hu hr h2 hs he (R j) (ha j) σ w a) hpay
  exact ⟨fun j => R j (β j), hβ, invariant_targets (P := P) hq hq' hu hr h1 h2
    (short_vars hq hq' hu hs) _ (fun j => hi j (β j))⟩

end

end Cslib.GameTheory.Debate.SAT.Recall
