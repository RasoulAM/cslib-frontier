/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/RE.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.RE

/-!
# Closure properties of computable predicates

Mathlib's `ComputablePred p` states that `p` has a computable Boolean indicator. Mathlib proves
closure under negation (`ComputablePred.not`); this file adds closure under conjunction,
disjunction, implication, composition with computable functions, comparisons of computable
natural-number functions, and bounded quantification. The bounded quantifiers are the computable
analogues of Mathlib's `PrimrecPred.forall_lt` and `PrimrecPred.exists_lt`: a bound computed from
the parameter, over a predicate decidable in the parameter and the bound variable together.
Unbounded existential quantification of a computable predicate gives an r.e. predicate
(`Cslib.ForMathlib.ComputablePred.rePred_exists`), and r.e. predicates are closed under
substitution of computable functions (`REPred.comp`). A predicate is r.e. exactly when it is the
domain of a code of `Nat.Partrec.Code`, evaluated at the encoded argument
(`rePred_iff_exists_code`).

The generic form of an incompleteness argument: if `p` is not r.e., then every r.e. predicate that
implies `p` misses a point of `p` (`REPred.exists_not_of_not_rePred`), and every decidable relation
`P a b` ("`b` is a proof of `a`") that is sound for `p` leaves a point of `p` without a proof
(`ComputablePred.exists_forall_not_of_not_rePred`). The variants
`REPred.exists_not_of_not_exists_rePred_iff` and
`ComputablePred.exists_forall_not_of_not_exists_rePred_iff` only assume that no r.e. predicate
agrees with `p` on a domain `D`, and find the point in `D`.

## Main results

* `Cslib.ForMathlib.ComputablePred.and`, `ComputablePred.or`, `ComputablePred.imp`:
  Boolean closure.
* `ComputablePred.comp`: substitution of a computable function.
* `ComputablePred.eq`, `ComputablePred.nat_le`, `ComputablePred.nat_lt`: comparisons of computable
  functions.
* `ComputablePred.forall_lt`, `Cslib.ForMathlib.ComputablePred.exists_lt`: bounded quantification.
* `ComputablePred.exists_mem_option`: existential quantification over a computable `Option`.
* `ComputablePred.exists_mem_list`: existential quantification over a computable list.
* `ComputablePred.forall_encode_lt`: universal quantification over the elements whose code lies
  below a computable bound.
* `Cslib.ForMathlib.ComputablePred.rePred_exists`: unbounded existential quantification gives an
  r.e. predicate.
* `REPred.comp`: substitution of a computable function into an r.e. predicate.
* `REPred.exists_not_of_not_rePred`, `REPred.exists_not_of_not_exists_rePred_iff`: an r.e.
  predicate that implies a non-r.e. predicate misses one of its points.
* `ComputablePred.exists_forall_not_of_not_rePred`,
  `ComputablePred.exists_forall_not_of_not_exists_rePred_iff`: a decidable proof relation that is
  sound for a non-r.e. predicate is incomplete.
* `rePred_iff_exists_code`: r.e. predicates are the domains of codes.
* `REPred.exists_computablePred`: an r.e. predicate is the projection of a computable relation.
* `Partrec.rePred_mem`: the graph of a partial computable function is r.e.
* `Cslib.ForMathlib.Partrec.of_computablePred_mem`: a partial function with a computable graph is
  partial recursive.
* `Cslib.ForMathlib.Computable.of_isLeast`: the least witness of a computable relation is a
  computable function of the parameter (unbounded search).
* `Cslib.ForMathlib.Nat.Partrec.Code.exists_computable_eval_eq`: programs for a uniformly partial
  recursive family can be computed from the parameter.
-/

public section

namespace Cslib.ForMathlib.ComputablePred

variable {α : Type*} [Primcodable α]

/-- Computable predicates are closed under conjunction. -/
protected theorem and {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a :=
  let ⟨_, hp⟩ := hp
  let ⟨_, hq⟩ := hq
  Computable.computablePred <| (Primrec.and.to_comp.comp hp hq).of_eq fun _ => by simp

end Cslib.ForMathlib.ComputablePred

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Computable predicates are closed under disjunction. -/
protected theorem or {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∨ q a :=
  let ⟨_, hp⟩ := hp
  let ⟨_, hq⟩ := hq
  Computable.computablePred <| (Primrec.or.to_comp.comp hp hq).of_eq fun _ => by simp

/-- Computable predicates are closed under implication. -/
protected theorem imp {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun _ => by
    classical
    exact imp_iff_not_or.symm

/-- Substituting a computable function into a computable predicate gives a computable
predicate. -/
protected theorem comp {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) :=
  let ⟨_, hp⟩ := hp
  (hp.comp hf).computablePred

/-- Equality of two computable functions is computable. -/
protected theorem eq {σ : Type*} [Primcodable σ] {f g : α → σ} (hf : Computable f)
    (hg : Computable g) : ComputablePred fun a => f a = g a := by
  classical
  exact (Primrec.eq.decide.to_comp.comp hf hg).computablePred

/-- Comparing two computable natural-number functions with `≤` is computable. -/
theorem nat_le {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a :=
  (Primrec.nat_le.decide.to_comp.comp hf hg).computablePred

/-- Comparing two computable natural-number functions with `<` is computable. -/
theorem nat_lt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a :=
  (Primrec.nat_lt.decide.to_comp.comp hf hg).computablePred

/-- Bounded universal quantification preserves computability: if `p a i` is computable in
`(a, i)` and the bound `f a` is computable, then `∀ i < f a, p a i` is computable. -/
theorem forall_lt {p : α → ℕ → Prop} (hp : ComputablePred (Function.uncurry p)) {f : α → ℕ}
    (hf : Computable f) : ComputablePred fun a => ∀ i < f a, p a i := by
  obtain ⟨b, hb, hpb⟩ := computable_iff.1 hp
  -- `F (a, n)` folds the indicator `b (a, i)` over `i < n` with `&&`.
  let F : α × ℕ → Bool := fun x =>
    Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && b (x.1, i)) x.2
  have hF : Computable F := Computable.nat_rec Computable.snd (Computable.const true)
    ((Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hb.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd)))).to₂)
  have key (a : α) (n : ℕ) : F (a, n) = true ↔ ∀ i < n, p a i := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      change (F (a, n) && b (a, n)) = true ↔ _
      rw [Bool.and_eq_true, ih, ← (congrFun hpb (a, n) : p a n = (b (a, n) = true))]
      exact ⟨fun ⟨h, h'⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) (· ▸ h'),
        fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩⟩
  exact computable_iff.2 ⟨fun a => F (a, f a), hF.comp (Computable.pair Computable.id hf),
    funext fun a => propext (key a (f a)).symm⟩

end ComputablePred

namespace Cslib.ForMathlib.ComputablePred

variable {α : Type*} [Primcodable α]

/-- Bounded existential quantification preserves computability: if `p a i` is computable in
`(a, i)` and the bound `f a` is computable, then `∃ i < f a, p a i` is computable. -/
theorem exists_lt {p : α → ℕ → Prop} (hp : ComputablePred (Function.uncurry p)) {f : α → ℕ}
    (hf : Computable f) : ComputablePred fun a => ∃ i < f a, p a i :=
  ((ComputablePred.forall_lt (p := fun a i => ¬p a i) hp.not hf).not).of_eq fun _ => by
    simp only [not_forall, not_not, exists_prop]

end Cslib.ForMathlib.ComputablePred

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Existential quantification over the value of a computable `Option` preserves computability:
if `p a b` is computable in `(a, b)` and `f` is computable, then `∃ b ∈ f a, p a b` is computable.
The universal form `∀ b ∈ f a, p a b` follows by negation. -/
theorem exists_mem_option {p : α → β → Prop} (hp : ComputablePred (Function.uncurry p))
    {f : α → Option β} (hf : Computable f) : ComputablePred fun a => ∃ b ∈ f a, p a b := by
  obtain ⟨g, hg, hpg⟩ := computable_iff.1 hp
  exact computable_iff.2 ⟨_, Computable.option_casesOn hf (Computable.const false)
      (hg.comp (Computable.fst.pair Computable.snd)).to₂,
    funext fun a => by cases f a <;> simp [show p a _ = _ from congrFun hpg (a, _)]⟩

/-- Existential quantification over the members of a list preserves computability: if `p a b` is
computable in `(a, b)` and the list `f a` is computable, then `∃ b ∈ f a, p a b` is computable.
This is the computable analogue of Mathlib's `PrimrecRel.exists_mem_list`. -/
theorem exists_mem_list {p : α → β → Prop} (hp : ComputablePred (Function.uncurry p))
    {f : α → List β} (hf : Computable f) : ComputablePred fun a => ∃ b ∈ f a, p a b := by
  -- whether the entry of `f a` at position `i`, if there is one, satisfies `p a`
  have hq : ComputablePred (Function.uncurry fun a i => ∃ b ∈ (f a)[i]?, p a b) :=
    exists_mem_option (p := fun x b => p x.1 b)
      (hp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.list_getElem?.comp (hf.comp Computable.fst) Computable.snd)
  exact (Cslib.ForMathlib.ComputablePred.exists_lt hq (Computable.list_length.comp hf)).of_eq
    fun a =>
    ⟨fun ⟨i, _, b, hb, h⟩ => ⟨b, List.mem_of_getElem? hb, h⟩, fun ⟨b, hb, h⟩ =>
      let ⟨i, hi, hib⟩ := List.getElem_of_mem hb
      ⟨i, hi, b, by simp [hi, hib], h⟩⟩

/-- Universal quantification over the elements of `β` whose code lies below a computable bound
preserves computability: there are finitely many of them, found by `decode₂`. -/
theorem forall_encode_lt {p : α → β → Prop} (hp : ComputablePred (Function.uncurry p))
    {f : α → ℕ} (hf : Computable f) :
    ComputablePred fun a => ∀ b : β, Encodable.encode b < f a → p a b := by
  have hq : ComputablePred fun q : α × ℕ => ∀ b ∈ Encodable.decode₂ β q.2, p q.1 b :=
    (exists_mem_option (p := fun q b => ¬p q.1 b)
      (hp.not.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Primrec.decode₂.to_comp.comp Computable.snd)).not.of_eq fun _ => by simp
  refine (forall_lt (p := fun a n => ∀ b ∈ Encodable.decode₂ β n, p a b) hq hf).of_eq fun a =>
    ⟨fun h b hb => h _ hb b (Encodable.mem_decode₂.mpr rfl), fun h n hn b hb => h b ?_⟩
  rwa [Encodable.mem_decode₂.mp hb]

end ComputablePred

namespace Cslib.ForMathlib.ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Unbounded existential quantification of a computable predicate is r.e.: search for a witness
by `Nat.rfind` over the codes of `β`. -/
theorem rePred_exists {p : α → β → Prop} (hp : ComputablePred (Function.uncurry p)) :
    REPred fun a => ∃ b, p a b := by
  obtain ⟨hdec, hp⟩ := hp
  let _ : ∀ a b, Decidable (p a b) := fun a b => hdec (a, b)
  let f : α → ℕ → Bool := fun a n =>
    ((Encodable.decode (α := β) n).map fun b => decide (p a b)).getD false
  have hp' : Computable fun q : (α × ℕ) × β => decide (p q.1.1 q.2) :=
    hp.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hf : Computable₂ f :=
    Computable.option_getD (Computable.option_map (Computable.decode.comp Computable.snd)
      hp'.to₂) (Computable.const false)
  refine (Partrec.rfind hf.partrec₂).dom_re.of_eq fun a => Nat.rfind_dom.trans
    ⟨fun ⟨n, hn, _⟩ => ?_,
      fun ⟨b, hb⟩ => ⟨Encodable.encode b, Part.mem_some_iff.2 (by simp [f, Encodable.encodek, hb]),
        fun _ => trivial⟩⟩
  cases hb : Encodable.decode (α := β) n with
  | none => simp [f, hb] at hn
  | some b => exact ⟨b, by simpa [f, hb] using (Part.mem_some_iff.1 hn).symm⟩

end Cslib.ForMathlib.ComputablePred

/-- Substituting a computable function into an r.e. predicate gives an r.e. predicate. -/
theorem REPred.comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : REPred p) {f : α → β} (hf : Computable f) : REPred fun a => p (f a) :=
  Partrec.comp hp hf

/-- **An r.e. predicate that implies a non-r.e. one misses a point, relative to a domain.** If no
r.e. predicate agrees with `p` on `D`, then every r.e. `S` that implies `p` misses some point of `D`
where `p` holds. -/
theorem REPred.exists_not_of_not_exists_rePred_iff {α : Type*} [Primcodable α] {D p S : α → Prop}
    (hp : ¬∃ T : α → Prop, REPred T ∧ ∀ a, D a → (T a ↔ p a)) (hS : REPred S)
    (hsound : ∀ a, S a → p a) : ∃ a, D a ∧ p a ∧ ¬S a := by
  by_contra hne
  exact hp ⟨S, hS, fun a ha => ⟨hsound a, fun h => by_contra fun hs => hne ⟨a, ha, h, hs⟩⟩⟩

/-- **An r.e. predicate that implies a non-r.e. one misses a point.** If `p` is not r.e., every
r.e. `S` that implies `p` misses some point where `p` holds. -/
theorem REPred.exists_not_of_not_rePred {α : Type*} [Primcodable α] {p S : α → Prop}
    (hp : ¬REPred p) (hS : REPred S) (hsound : ∀ a, S a → p a) : ∃ a, p a ∧ ¬S a :=
  let ⟨a, _, h⟩ := hS.exists_not_of_not_exists_rePred_iff (D := fun _ => True)
    (fun ⟨_, hT, hTp⟩ => hp (hT.of_eq fun a => hTp a trivial)) hsound
  ⟨a, h⟩

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- **A sound decidable proof relation for a non-r.e. predicate is incomplete, relative to a
domain.** If no r.e. predicate agrees with `p` on `D`, and `P a b` ("`b` is a proof of `a`") is
decidable and only points of `p` have proofs, then some point of `D` where `p` holds has no
proof. -/
theorem exists_forall_not_of_not_exists_rePred_iff {D p : α → Prop} {P : α → β → Prop}
    (hP : ComputablePred (Function.uncurry P))
    (hp : ¬∃ T : α → Prop, REPred T ∧ ∀ a, D a → (T a ↔ p a)) (hsound : ∀ a b, P a b → p a) :
    ∃ a, D a ∧ p a ∧ ∀ b, ¬P a b :=
  let ⟨a, ha, h, hS⟩ :=
    (Cslib.ForMathlib.ComputablePred.rePred_exists hP).exists_not_of_not_exists_rePred_iff hp
      fun a ⟨b, hb⟩ => hsound a b hb
  ⟨a, ha, h, fun b hb => hS ⟨b, hb⟩⟩

/-- **A sound decidable proof relation for a non-r.e. predicate is incomplete.** If `p` is not
r.e., and `P a b` ("`b` is a proof of `a`") is decidable and only points of `p` have proofs, then
some point where `p` holds has no proof. -/
theorem exists_forall_not_of_not_rePred {p : α → Prop} {P : α → β → Prop}
    (hP : ComputablePred (Function.uncurry P)) (hp : ¬REPred p) (hsound : ∀ a b, P a b → p a) :
    ∃ a, p a ∧ ∀ b, ¬P a b := by
  obtain ⟨a, h, hS⟩ :=
    (Cslib.ForMathlib.ComputablePred.rePred_exists hP).exists_not_of_not_rePred hp
      fun a ⟨b, hb⟩ => hsound a b hb
  exact ⟨a, h, fun b hb => hS ⟨b, hb⟩⟩

end ComputablePred

/-- A predicate is r.e. exactly when it is the domain of a code: `p a` holds iff the code `c`
halts on `encode a`. -/
theorem rePred_iff_exists_code {α : Type*} [Primcodable α] {p : α → Prop} :
    REPred p ↔ ∃ c : Nat.Partrec.Code, ∀ a, p a ↔ (c.eval (Encodable.encode a)).Dom := by
  refine ⟨fun hp => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
    exact ⟨c, fun a => by simp [hc, Encodable.encodek, Part.assert]⟩
  · exact ((Nat.Partrec.Code.eval_part.comp (Computable.const c) Computable.encode).dom_re).of_eq
      fun a => (hc a).symm

/-- **Normal form of r.e. predicates.** An r.e. predicate is the projection of a computable
relation: `p a` holds iff `R a k` for some `k`. Here `R a k` says that `evaln` with fuel `k`
(a search stage, not a literal step count: `evaln_bound` also requires the input to be below `k`)
returns a value for a code of `p` on `a`. -/
theorem REPred.exists_computablePred {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) :
    ∃ R : α → ℕ → Prop, ComputablePred (Function.uncurry R) ∧ ∀ a, p a ↔ ∃ k, R a k := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hp
  refine ⟨fun a k => (Nat.Partrec.Code.evaln k c (Encodable.encode a)).isSome, ?_, fun a => ?_⟩
  · exact Computable.computablePred <| (Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair
        (Primrec.encode.comp Primrec.fst)))).to_comp.of_eq fun q => by simp [Function.uncurry]
  · rw [hc, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
    exact ⟨fun ⟨x, k, h⟩ => ⟨k, x, h⟩, fun ⟨k, x, h⟩ => ⟨x, k, h⟩⟩

/-- The graph of a partial computable function is r.e.: `b ∈ f a` is semidecided by evaluating
`f a` and comparing the result with `b`. -/
theorem Partrec.rePred_mem {α σ : Type*} [Primcodable α] [Primcodable σ] {f : α →. σ}
    (hf : Partrec f) : REPred fun q : α × σ => q.2 ∈ f q.1 := by
  classical
  have h : Partrec fun q : α × σ =>
      (f q.1).bind fun w => bif decide (w = q.2) then Part.some () else Part.none :=
    (hf.comp Computable.fst).bind (Partrec.cond (Primrec.eq.decide.to_comp.comp Computable.snd
      (Computable.snd.comp Computable.fst)) (Partrec.const' (Part.some ())) Partrec.none)
  refine h.dom_re.of_eq fun q => ⟨fun ⟨hd, hc⟩ => ?_, fun hq => ⟨Part.dom_iff_mem.mpr ⟨_, hq⟩, ?_⟩⟩
  · have hdec : decide ((f q.1).get hd = q.2) = true := by
      by_contra hne
      simp only [Bool.not_eq_true] at hne
      simp [hne] at hc
    exact of_decide_eq_true hdec ▸ Part.get_mem hd
  · simp [Part.get_eq_of_mem hq]

namespace Cslib.ForMathlib.Partrec

/-- A partial function with computable graph is partial recursive: search valid output encodings
for its unique value, diverging if there is none. -/
theorem of_computablePred_mem {α β : Type*} [Primcodable α] [Primcodable β] {f : α →. β}
    (hf : ComputablePred fun q : α × β => q.2 ∈ f q.1) : Partrec f := by
  obtain ⟨b, hb, hpb⟩ := ComputablePred.computable_iff.1 hf
  let step (a : α) (n : ℕ) : Option β :=
    (Encodable.decode₂ β n).bind fun y => bif b (a, y) then some y else none
  have hstep : Computable₂ step :=
    Computable.option_bind (Primrec.decode₂.to_comp.comp Computable.snd)
      (Computable.cond (hb.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂
  have sound {a n y} (hy : y ∈ step a n) : y ∈ f a := by
    obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hy)
    cases hbw : b (a, w) with
    | false => simp [hbw] at hw
    | true =>
      rw [hbw, Bool.cond_true, Option.some.injEq] at hw
      exact hw ▸ (congrFun hpb (a, w)).to_iff.2 hbw
  refine (Partrec.rfindOpt hstep).of_eq fun a => Part.ext fun y => ⟨?_, ?_⟩
  · exact fun hy => (Nat.rfindOpt_spec hy).elim fun _ hw => sound hw
  · intro hy
    have hs : y ∈ step a (Encodable.encode y) := by
      simp [step, Encodable.decode₂_encode, (congrFun hpb (a, y)).to_iff.1 hy]
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (Nat.rfindOpt_dom.2 ⟨_, y, hs⟩)
    obtain ⟨_, hs'⟩ := Nat.rfindOpt_spec hw
    exact Part.mem_unique (sound hs') hy ▸ hw

end Cslib.ForMathlib.Partrec

namespace Cslib.ForMathlib.Computable

/-- If `f a` is the least `m` with `F a m` for every `a`, and `F` is a computable relation, then
`f` is computable: `f a` is found by unbounded search (`Nat.rfind`). -/
theorem of_isLeast {α : Type*} [Primcodable α] {F : α → ℕ → Prop}
    (hF : ComputablePred (Function.uncurry F)) {f : α → ℕ}
    (hf : ∀ a, IsLeast {m | F a m} (f a)) : Computable f := by
  obtain ⟨c, hc, hcF⟩ := ComputablePred.computable_iff.1 hF
  have e : ∀ a m, c (a, m) = true ↔ F a m := fun a m => (iff_of_eq (congrFun hcF (a, m))).symm
  refine Partrec.of_eq_tot (Partrec.rfind hc.to₂.partrec₂) fun a => Nat.mem_rfind.2 ⟨?_, ?_⟩
  · simpa using (e a (f a)).2 (hf a).1
  · intro m hm
    have : ¬c (a, m) = true := fun h => absurd ((hf a).2 ((e a m).1 h)) (not_le.2 hm)
    simpa using this

end Cslib.ForMathlib.Computable

namespace Cslib.ForMathlib.Nat.Partrec.Code

/-- Programs for the members of a uniformly partial recursive family can be computed from the
parameter. This is the s-m-n theorem for `Nat.Partrec.Code`. -/
theorem exists_computable_eval_eq {α : Type*} [Primcodable α] {F : α → ℕ →. ℕ} (hF : Partrec₂ F) :
    ∃ s : α → Nat.Partrec.Code, Computable s ∧ ∀ a n, (s a).eval n = F a n := by
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.1 <| Partrec.nat_iff.1 <|
    (Computable.ofOption (Primrec.decode₂.to_comp.comp
      (Computable.fst.comp Computable.unpair))).bind
      (hF.comp Computable.snd (Computable.snd.comp (Computable.unpair.comp Computable.fst))).to₂
  exact ⟨fun a => d.curry (Encodable.encode a),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const d) Computable.encode,
    fun a n => by simp [Nat.Partrec.Code.eval_curry, hd, Encodable.decode₂_encode]⟩

end Cslib.ForMathlib.Nat.Partrec.Code
