/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Problems.TQBF.Closed
public import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree
public import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Counting the satisfying assignments of a Boolean formula

`QBF.modelCount φ` is the number of satisfying assignments of a formula `φ`: the sets of free
variables of `φ` whose indicator makes `φ` true. For a quantifier-free formula, a Boolean formula
not necessarily in conjunctive normal form, this is the count `#(φ)` of [Arora and Barak, draft
§9.3.2, printed p. 181][AroraBarak07], and `φ` belongs to their `⊕SAT` (Definition 9.14) exactly
when the count is odd. `Cslib.Complexity.SharpSAT` is the count for formulas in conjunctive normal
form.

The counting verifier `Cslib.Complexity.SharpFormula.verifier` reads a certificate as the values
of the free variables of `φ` without repetition, in the order of
`Cslib.Logic.PL.QBF.distinctFreeVars`, and evaluates `φ` from its tokens. On a quantifier-free
formula it accepts exactly one certificate of that length for each satisfying assignment
(`Cslib.Complexity.SharpFormula.acceptCount_verifier`), and it runs in polynomial time
(`Cslib.Complexity.SharpFormula.computableInPolyTime_verifier`).

## Main definitions

* `Cslib.Logic.PL.QBF.modelCount`: the number of satisfying assignments of the free variables.
* `Cslib.Logic.PL.QBF.distinctFreeVars`: the free variables without repetition.
* `Cslib.Complexity.SharpFormula.verifier`: the counting verifier.
* `Cslib.Logic.PL.QBF.distinctFreeVarsImpl`, `Cslib.Complexity.SharpFormula.trueVarsImpl`,
  `Cslib.Complexity.SharpFormula.verifierImpl`: compiled hash-backed implementations.

## Main results

* `Cslib.Complexity.SharpFormula.acceptCount_verifier`: one certificate for each satisfying
  assignment.
* `Cslib.Complexity.SharpFormula.computableInPolyTime_verifier`: the verifier is polynomial-time.
* `Cslib.Logic.PL.QBF.three_mul_length_distinctFreeVars_le`,
  `Cslib.Complexity.SharpFormula.computableInPolyTime_length_distinctFreeVars`: the certificate
  length is at most a third of the length of the encoding and computable in unary.
* `Cslib.Logic.PL.QBF.distinctFreeVars_eq_distinctFreeVarsImpl`,
  `Cslib.Complexity.SharpFormula.trueVars_eq_trueVarsImpl`,
  `Cslib.Complexity.SharpFormula.verifier_eq_verifierImpl`: `@[csimp]` equivalences for compiled
  evaluation.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft][AroraBarak07]
-/

public section

namespace Cslib.Logic.PL.QBF

variable {V : Type*} [DecidableEq V]

/-- **The number of satisfying assignments** of `φ`: the sets `S` of free variables of `φ` such
that `φ` is true when exactly the variables of `S` are true. -/
@[expose] def modelCount (φ : QBF V) : ℕ :=
  (φ.freeVars.powerset.filter fun S => φ.eval (fun v => decide (v ∈ S)) = true).card

/-- The free variables of a formula over `ℕ`, without repetition. -/
@[expose] def distinctFreeVars (φ : QBF ℕ) : List ℕ :=
  φ.freeVarList.eraseDupsBy fun a b => decide (a = b)

theorem nodup_distinctFreeVars (φ : QBF ℕ) : φ.distinctFreeVars.Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_distinctFreeVars {φ : QBF ℕ} {v : ℕ} : v ∈ φ.distinctFreeVars ↔ v ∈ φ.freeVars := by
  rw [distinctFreeVars, List.mem_eraseDupsBy_eq, mem_freeVarList]

/-- A formula has at least as many tokens as free variables, counted with multiplicity. -/
theorem length_freeVarList_le_length_tokens (φ : QBF ℕ) :
    φ.freeVarList.length ≤ φ.tokens.length := by
  induction φ with
  | var _ | top | bot => simp [freeVarList, tokens]
  | not _ ih => simp only [freeVarList, tokens, List.length_cons]; omega
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ =>
    simp only [freeVarList, tokens, List.length_cons, List.length_append]; omega
  | ex v φ ih | all v φ ih =>
    simp only [freeVarList, tokens, List.length_cons]
    have := (List.filter_sublist (l := φ.freeVarList) (p := (· != v))).length_le
    omega

/-- Each free variable takes at least three bits of the encoding. -/
theorem three_mul_length_distinctFreeVars_le (φ : QBF ℕ) :
    3 * φ.distinctFreeVars.length ≤ (Cslib.Complexity.encQBF φ).length := by
  exact (Nat.mul_le_mul_left 3 (List.eraseDupsBy_sublist.length_le.trans
    (length_freeVarList_le_length_tokens φ))).trans (Cslib.Complexity.three_mul_length_tokens_le φ)

/-! ### Compiled free-variable extraction -/

private def workMeasure {α : Type} : List (QBF ℕ ⊕ α) → ℕ
  | [] => 0
  | .inl φ :: rest => 2 * φ.size + workMeasure rest
  | .inr _ :: rest => 1 + workMeasure rest

private def freeVarsLoop :
    List (QBF ℕ ⊕ ℕ) → Std.HashMap ℕ ℕ → Std.HashSet ℕ → List ℕ → List ℕ
  | [], _, _, revOut => revOut.reverse
  | .inl (.var v) :: work, bound, seen, revOut =>
    if bound.getD v 0 == 0 && !seen.contains v then
      freeVarsLoop work bound (seen.insert v) (v :: revOut)
    else
      freeVarsLoop work bound seen revOut
  | .inl .top :: work, bound, seen, revOut =>
    freeVarsLoop work bound seen revOut
  | .inl .bot :: work, bound, seen, revOut =>
    freeVarsLoop work bound seen revOut
  | .inl (.not φ) :: work, bound, seen, revOut =>
    freeVarsLoop (.inl φ :: work) bound seen revOut
  | .inl (.and φ ψ) :: work, bound, seen, revOut =>
    freeVarsLoop (.inl φ :: .inl ψ :: work) bound seen revOut
  | .inl (.or φ ψ) :: work, bound, seen, revOut =>
    freeVarsLoop (.inl φ :: .inl ψ :: work) bound seen revOut
  | .inl (.ex v φ) :: work, bound, seen, revOut =>
    freeVarsLoop (.inl φ :: .inr v :: work) (bound.insert v (bound.getD v 0 + 1)) seen revOut
  | .inl (.all v φ) :: work, bound, seen, revOut =>
    freeVarsLoop (.inl φ :: .inr v :: work) (bound.insert v (bound.getD v 0 + 1)) seen revOut
  | .inr v :: work, bound, seen, revOut =>
    freeVarsLoop work (bound.insert v (bound.getD v 0 - 1)) seen revOut
termination_by work => workMeasure work
decreasing_by
  all_goals
    simp only [workMeasure, QBF.size]
    omega

/-- Compiled single-pass `Std.HashMap`/`Std.HashSet` implementation of `distinctFreeVars`. -/
def distinctFreeVarsImpl (φ : QBF ℕ) : List ℕ :=
  freeVarsLoop [.inl φ] (Std.HashMap.emptyWithCapacity 0) (Std.HashSet.emptyWithCapacity 8) []

private def workFreeVars : List (QBF ℕ ⊕ ℕ) → (ℕ → ℕ) → List ℕ
  | [], _ => []
  | .inl φ :: work, b => φ.freeVarList.filter (fun v => b v == 0) ++ workFreeVars work b
  | .inr v :: work, b => workFreeVars work fun x => if x = v then b x - 1 else b x

private theorem workFreeVars_quant (φ : QBF ℕ) (v : ℕ) (work : List (QBF ℕ ⊕ ℕ))
    (bound : Std.HashMap ℕ ℕ) :
    workFreeVars (.inl φ :: .inr v :: work)
        (fun x => (bound.insert v (bound.getD v 0 + 1)).getD x 0) =
      (φ.freeVarList.filter (· != v)).filter (fun x => bound.getD x 0 == 0) ++
        workFreeVars work (fun x => bound.getD x 0) := by
  simp only [workFreeVars, List.filter_filter]
  congr 1
  · refine List.filter_congr fun x _ => ?_
    rw [Std.HashMap.getD_insert]
    grind
  · refine congrArg (workFreeVars work) (funext fun x => ?_)
    rw [Std.HashMap.getD_insert]
    grind

private theorem freeVarsLoop_eq (work : List (QBF ℕ ⊕ ℕ))
    (bound : Std.HashMap ℕ ℕ) (seen : Std.HashSet ℕ) (revOut : List ℕ)
    (hseen : ∀ x, seen.contains x = revOut.contains x) :
    freeVarsLoop work bound seen revOut =
      List.eraseDupsBy.loop (fun a b => decide (a = b))
        (workFreeVars work fun x => bound.getD x 0) revOut := by
  fun_induction freeVarsLoop work bound seen revOut with
  | case1 bound seen revOut => rfl
  | case2 v work bound seen revOut hcond ih =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hany : revOut.any (fun b => decide (v = b)) = false := by
      rw [hseen v] at hcond
      grind [List.any_eq_false]
    have hseen' (x : ℕ) : (seen.insert v).contains x = (v :: revOut).contains x := by
      rw [Std.HashSet.contains_insert, List.contains_cons, hseen]
      grind
    rw [ih hseen']
    simp only [workFreeVars, freeVarList, List.filter_cons, hcond.1, ↓reduceIte,
      List.filter_nil, List.singleton_append, List.eraseDupsBy.loop, hany]
  | case3 v work bound seen revOut hcond ih =>
    rw [ih hseen]
    simp only [workFreeVars, freeVarList, List.filter_cons, List.filter_nil]
    cases hb : bound.getD v 0 == 0
    · simp
    · have hs : seen.contains v = true := by
        simpa [hb] using hcond
      have hany : revOut.any (fun b => decide (v = b)) = true := by
        rw [hseen v] at hs
        simpa [List.any_eq_true, List.contains_eq_mem] using hs
      simp [List.eraseDupsBy.loop, hany]
  | case4 work bound seen revOut ih | case5 work bound seen revOut ih
  | case6 φ work bound seen revOut ih =>
    rw [ih hseen]
    simp [workFreeVars, freeVarList]
  | case7 φ ψ work bound seen revOut ih | case8 φ ψ work bound seen revOut ih =>
    rw [ih hseen]
    simp [workFreeVars, freeVarList, List.filter_append, List.append_assoc]
  | case9 v φ work bound seen revOut ih | case10 v φ work bound seen revOut ih =>
    rw [ih hseen, workFreeVars_quant]
    rfl
  | case11 v work bound seen revOut ih =>
    rw [ih hseen]
    refine congrArg (fun l => List.eraseDupsBy.loop _ l revOut)
      (congrArg (workFreeVars work) (funext fun x => ?_))
    rw [Std.HashMap.getD_insert]
    grind

/-- Replace `QBF.distinctFreeVars` with `QBF.distinctFreeVarsImpl` during compilation. -/
@[csimp]
theorem distinctFreeVars_eq_distinctFreeVarsImpl : @distinctFreeVars = @distinctFreeVarsImpl := by
  funext φ
  rw [distinctFreeVarsImpl, freeVarsLoop_eq]
  · simp [distinctFreeVars, List.eraseDupsBy, workFreeVars]
  · intro x
    simp [Std.HashSet.contains_emptyWithCapacity]

end Cslib.Logic.PL.QBF

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

namespace SharpFormula

/-- The variables of the list `vs` made true by the certificate `w`: the variable at position `i`
of `vs` takes the value of bit `i` of `w`. -/
@[expose] def trueVars (vs : List ℕ) (w : List Bool) : List ℕ :=
  vs.filter fun v => w.getD (vs.idxOf v) false

/-- **The counting verifier for Boolean formulas**: the certificate gives the values of the free
variables in the order of `distinctFreeVars`, and `φ` is evaluated from its tokens under the
assignment making exactly the variables of `trueVars` true. -/
@[expose] def verifier (x : QBF ℕ × List Bool) : Bool :=
  (x.1.tokens.reverse.foldl
    (QBF.evalStep fun v => (trueVars x.1.distinctFreeVars x.2).contains v) []).headD false

/-- On a quantifier-free formula the verifier evaluates it. -/
theorem verifier_eq {φ : QBF ℕ} (hφ : φ.QuantifierFree) (w : List Bool) :
    verifier (φ, w) = φ.eval fun v => (trueVars φ.distinctFreeVars w).contains v := by
  rw [verifier, QBF.foldl_evalStep hφ, List.headD_cons]

/-- **The counting verifier accepts one certificate for each satisfying assignment** of a
quantifier-free formula: certificates of length `|distinctFreeVars φ|`. -/
theorem acceptCount_verifier {φ : QBF ℕ} (hφ : φ.QuantifierFree) :
    acceptCount verifier φ φ.distinctFreeVars.length = φ.modelCount := by
  classical
  set vs := φ.distinctFreeVars with hvs
  have hnd : vs.Nodup := QBF.nodup_distinctFreeVars φ
  have hidx (i : Fin vs.length) : vs.idxOf vs[(i : ℕ)] = i := hnd.idxOf_getElem _ _
  -- the set of variables made true by a certificate
  let S (w : Fin vs.length → Bool) : Finset ℕ := (trueVars vs (List.ofFn w)).toFinset
  have hmemS (w : Fin vs.length → Bool) (v : ℕ) :
      v ∈ S w ↔ v ∈ vs ∧ (List.ofFn w).getD (vs.idxOf v) false = true := by
    simp [S, trueVars]
  have hS (w : Fin vs.length → Bool) :
      (fun v => (trueVars vs (List.ofFn w)).contains v) = fun v => decide (v ∈ S w) := by
    funext v
    simp [S]
  -- the certificate of a set of free variables
  let W (T : Finset ℕ) : Fin vs.length → Bool := fun i => decide (vs[(i : ℕ)] ∈ T)
  have hSW {T : Finset ℕ} (hT : T ⊆ φ.freeVars) : S (W T) = T := by
    ext v
    rw [hmemS]
    by_cases hv : v ∈ vs
    · rw [List.getD_ofFn_of_lt _ (List.idxOf_lt_length_of_mem hv)]
      simp [hv, W, List.getElem_idxOf]
    · exact iff_of_false (fun h => hv h.1) (fun h => hv (QBF.mem_distinctFreeVars.2 (hT h)))
  unfold acceptCount QBF.modelCount
  refine Finset.card_bij' (fun w _ => S w) (fun T _ => W T) (fun w hw => ?_) (fun T hT => ?_)
    (fun w _ => ?_) (fun T hT => hSW (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun v hv => ?_, ?_⟩
    · exact QBF.mem_distinctFreeVars.1 ((hmemS w v).1 hv).1
    · rw [← hS, ← verifier_eq hφ, hw]
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [verifier_eq hφ, hS, hSW hT.1, hT.2]
  · funext i
    have := hmemS w vs[(i : ℕ)]
    rw [hidx, List.getD_ofFn_of_lt _ i.isLt] at this
    simp [W, this, List.getElem_mem]

/-! ### Polynomial time -/

/-- The free variables without repetition are listed in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_distinctFreeVars :
    ComputableInPolyTime QBF.distinctFreeVars encQBF (encList encNat) := by
  unfold QBF.distinctFreeVars
  fun_prop

/-- The length of a certificate is computable in polynomial time, in unary. -/
@[fun_prop]
theorem computableInPolyTime_length_distinctFreeVars :
    ComputableInPolyTime (fun φ : QBF ℕ => φ.distinctFreeVars.length) encQBF encUnary := by
  fun_prop

/-- The counting verifier is polynomial-time, including on certificates of arbitrary length. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd encQBF encBits) encBool := by
  have _ : ComputableInPolyTime (fun x : QBF ℕ × List Bool => trueVars x.1.distinctFreeVars x.2)
      (encProd encQBF encBits) (encList encNat) := by polytime [trueVars]
  unfold verifier
  exact computableInPolyTime_evalTokens.comp
    (g := fun x : QBF ℕ × List Bool => (x.1, trueVars x.1.distinctFreeVars x.2)) (by polytime)

/-! ### Compiled verifier implementation -/

private def buildValMap : List ℕ → List Bool → Std.HashMap ℕ Bool → Std.HashMap ℕ Bool
  | [], _, m => m
  | _ :: _, [], m => m
  | v :: vs, b :: w, m => buildValMap vs w (m.insertIfNew v b)

/-- Compiled single-pass `Std.HashMap` implementation of `trueVars`. -/
def trueVarsImpl (vs : List ℕ) (w : List Bool) : List ℕ :=
  if w.isEmpty then []
  else
    let valMap := buildValMap vs w (Std.HashMap.emptyWithCapacity 8)
    vs.filter fun v => valMap.getD v false

private theorem buildValMap_getElem? (vs : List ℕ) (w : List Bool) (m : Std.HashMap ℕ Bool)
    (v : ℕ) :
    (buildValMap vs w m)[v]? = m[v]?.or (if v ∈ vs then w[vs.idxOf v]? else none) := by
  induction vs generalizing w m with
  | nil => simp [buildValMap]
  | cons x vs ih =>
    cases w with
    | nil => simp [buildValMap]
    | cons b w =>
      rw [buildValMap, ih, Std.HashMap.getElem?_insertIfNew]
      by_cases hxv : x = v
      · subst hxv
        by_cases hxm : x ∈ m
        · simp [hxm]
        · simp [hxm]
      · simp [hxv, Ne.symm hxv, List.idxOf_cons_ne _ hxv]

private theorem buildValMap_getD_empty (vs : List ℕ) (w : List Bool) (v : ℕ) :
    (buildValMap vs w (Std.HashMap.emptyWithCapacity 8)).getD v false =
      (trueVars vs w).contains v := by
  rw [Std.HashMap.getD_eq_getD_getElem?, buildValMap_getElem?]
  by_cases hv : v ∈ vs
  · simp [trueVars, hv, List.getD_eq_getElem?_getD]
  · simp [trueVars, hv]

/-- Replace `SharpFormula.trueVars` with `SharpFormula.trueVarsImpl` during compilation. -/
@[csimp]
theorem trueVars_eq_trueVarsImpl : @trueVars = @trueVarsImpl := by
  funext vs w
  cases w with
  | nil => simp [trueVars, trueVarsImpl]
  | cons b w =>
    simp only [trueVarsImpl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, trueVars]
    refine List.filter_congr fun v hv => ?_
    rw [buildValMap_getD_empty]
    simp [trueVars, hv]

private def evalLoop (σ : ℕ → Bool) :
    List (QBF ℕ ⊕ (QBF.Kind × ℕ)) → List Bool → List Bool
  | [], stack => stack
  | .inl (.var v) :: work, stack =>
    evalLoop σ work (QBF.evalStep σ stack (.var, v))
  | .inl .top :: work, stack =>
    evalLoop σ work (QBF.evalStep σ stack (.top, 0))
  | .inl .bot :: work, stack =>
    evalLoop σ work (QBF.evalStep σ stack (.bot, 0))
  | .inl (.not φ) :: work, stack =>
    evalLoop σ (.inl φ :: .inr (.not, 0) :: work) stack
  | .inl (.and φ ψ) :: work, stack =>
    evalLoop σ (.inl ψ :: .inl φ :: .inr (.and, 0) :: work) stack
  | .inl (.or φ ψ) :: work, stack =>
    evalLoop σ (.inl ψ :: .inl φ :: .inr (.or, 0) :: work) stack
  | .inl (.ex v φ) :: work, stack =>
    evalLoop σ (.inl φ :: .inr (.ex, v) :: work) stack
  | .inl (.all v φ) :: work, stack =>
    evalLoop σ (.inl φ :: .inr (.all, v) :: work) stack
  | .inr t :: work, stack =>
    evalLoop σ work (QBF.evalStep σ stack t)
termination_by work => QBF.workMeasure work
decreasing_by
  all_goals
    simp only [QBF.workMeasure, QBF.size]
    omega

/-- Compiled linear-pass implementation of `verifier` with hoisted variable-value hash map. -/
def verifierImpl : QBF ℕ × List Bool → Bool
  | (φ, w) =>
    let valMap :=
      if w.isEmpty then Std.HashMap.emptyWithCapacity 0
      else buildValMap (QBF.distinctFreeVarsImpl φ) w (Std.HashMap.emptyWithCapacity 8)
    (evalLoop (fun v => valMap.getD v false) [.inl φ] []).headD false

private def evalWorkStep (σ : ℕ → Bool) (stack : List Bool) :
    QBF ℕ ⊕ (QBF.Kind × ℕ) → List Bool
  | .inl φ => φ.tokens.reverse.foldl (QBF.evalStep σ) stack
  | .inr t => QBF.evalStep σ stack t

private theorem evalLoop_eq (σ : ℕ → Bool)
    (work : List (QBF ℕ ⊕ (QBF.Kind × ℕ))) (stack : List Bool) :
    evalLoop σ work stack = work.foldl (evalWorkStep σ) stack := by
  fun_induction evalLoop σ work stack with
  | case1 stack => rfl
  | case2 v work stack ih | case3 work stack ih | case4 work stack ih | case10 t work stack ih =>
    exact ih
  | case5 φ work stack ih | case8 v φ work stack ih | case9 v φ work stack ih =>
    rw [ih]
    simp [evalWorkStep, QBF.tokens]
  | case6 φ ψ work stack ih | case7 φ ψ work stack ih =>
    rw [ih]
    simp [evalWorkStep, QBF.tokens]

/-- Replace `SharpFormula.verifier` with `SharpFormula.verifierImpl` during compilation. -/
@[csimp]
theorem verifier_eq_verifierImpl : @verifier = @verifierImpl := by
  funext ⟨φ, w⟩
  simp only [verifier, verifierImpl]
  rw [evalLoop_eq]
  simp only [List.foldl_cons, List.foldl_nil, evalWorkStep]
  cases w with
  | nil =>
    have hfun : (fun v => (trueVars φ.distinctFreeVars []).contains v) =
        fun v => (Std.HashMap.emptyWithCapacity 0 : Std.HashMap ℕ Bool).getD v false := by
      funext v
      simp [trueVars]
    simp only [List.isEmpty_nil, ↓reduceIte, hfun]
  | cons b w =>
    have hfun : (fun v => (trueVars φ.distinctFreeVars (b :: w)).contains v) =
        fun v => (buildValMap (QBF.distinctFreeVarsImpl φ) (b :: w)
          (Std.HashMap.emptyWithCapacity 8)).getD v false := by
      funext v
      rw [← QBF.distinctFreeVars_eq_distinctFreeVarsImpl, buildValMap_getD_empty]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hfun]

end SharpFormula

end Cslib.Complexity
