/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaBoundedCorrecting
public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizingPairs
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten

/-!
# Synchronization for all kinds of messages

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4, pp. 535–537] define uniformly
`(γ, η)`-synchronous codes (Definition 4.2) and `(γ, η)`-synchronizing pairs (Definition 4.3)
for `η ∈ {*, ω, -ω, ≤ω, ≤-ω, ζ, ≤ζ}` and prove Theorem 4.3 for `η ∈ {*, ≤ω, ≤-ω, ≤ζ}`. The
modules ChannelSynchronization and ChannelSynchronizationLeOmega cover `η ∈ {*, ≤ω}` for
channels on `𝓘(X^{≤ω})`. This file states Definitions 4.2 and 4.3 for channels on all word
schemata (`FullChannel`) and given contexts and messages, spells out Definition 4.2 for the
index sets `η ∈ {≤-ω, ≤ζ}` of Theorem 4.3, proves Theorem 4.3 for `η = ≤-ω`, and proves it for
`η = ≤ζ` in the direction (b) ⇒ (a) and, for stationary length-preserving channels, also
(a) ⇒ (b). For `η ∈ {ω, -ω, ζ}`, which Theorem 4.3 does not treat, the definitions are the
generic ones with the contexts and messages of the table below.

In both definitions the received message is `u w' v` with a finite middle part `w'` and words
`u, v ∈ S(X^{≤η})` for which the concatenation is defined; by the table of p. 516 this means
`u ∈ X^{≤-ω}` and `v ∈ X^{≤ω}`, and the same holds for the input contexts `z₁, z₂`. So the
contexts range over `X^{≤-ω} ∩ X^{≤η}` on the left and `X^{≤ω} ∩ X^{≤η}` on the right:

| `η` | left contexts | right contexts | messages `z₁ w`, `w z₂` | messages `u w' v`, `z₁ w z₂` |
|---|---|---|---|---|
| `ω` | finite | `≤ω` | `S(K^{≤ω})` | `S(K^ω)` |
| `-ω` | `≤-ω` | finite | `S(K^{≤-ω})` | `S(K^{-ω})` |
| `ζ` | `≤-ω` | `≤ω` | `S(K^{≤ζ})` | `S(K^ζ)` |
| `≤-ω` | `≤-ω` | finite | `S(K^{≤-ω})` | `S(K^{≤-ω})` |
| `≤ζ` | `≤-ω` | `≤ω` | `S(K^{≤ζ})` | `S(K^{≤ζ})` |

`AnySchema.glue u a v` is the concatenation `u a v` for such contexts and a finite word `a`
(`AnySchema.append₃_eq_glue`). As in module ChannelSynchronizationLeOmega, the middle parts
`w'`, `x`, `y` are finite words, which they are for channels with `𝒫₀`, and Definition 3.2 for
the factorization `(u)(w')(v)` with possibly infinite outer factors asks, at all times at which
the whole output is received for the whole input, that every block of consecutive factors is
received for the corresponding input block (`FullChannel.IsAdmissibleFor₃`), with the times of
the whole words as printed. The standing assumptions of the source (P-channel,
`(γ, η)`-correcting) are not part of the definitions.

## Main definitions

* `AnySchema.glue`: the concatenation `u a v` for `u ∈ X^{≤-ω}`, a finite word `a` and
  `v ∈ X^{≤ω}`.
* `FullChannel.IsAdmissibleFor₃`: Definition 3.2 for three factors with possibly infinite outer
  factors.
* `FullChannel.IsUniformlySynchronousOn`, `FullChannel.IsSynchronizingPairOn`,
  `FullChannel.HasSynchronizingPairsOn`: Definitions 4.2, 4.3 and statement (b) of Theorem 4.3
  for given sets of contexts and messages, and their instances
  `FullChannel.IsUniformlySynchronousLeNegOmega`, `FullChannel.IsUniformlySynchronousLeZeta`,
  `FullChannel.HasSynchronizingPairsLeNegOmega` and `FullChannel.HasSynchronizingPairsLeZeta`.

## Main results

* `FullChannel.IsUniformlySynchronousOn.hasSynchronizingPairsOn_of_regroupsRight` and
  `FullChannel.HasSynchronizingPairsOn.isUniformlySynchronousOn`: Theorem 4.3 for given
  contexts (`FullChannel.IsContextPair`), following the source's proof as in module
  ChannelSynchronizationLeOmega; (a) ⇒ (b) also assumes the regrouping step
  `FullChannel.RegroupsRight`, which holds when one side is finite
  (`FullChannel.regroupsRight_of_fin`).
* `FullChannel.exists_isUniformlySynchronousLeNegOmega_iff`: Theorem 4.3, `η = ≤-ω`.
* `FullChannel.HasSynchronizingPairsLeZeta.isUniformlySynchronousLeZeta`: Theorem 4.3,
  `η = ≤ζ`, (b) ⇒ (a), which does not regroup.
* `FullChannel.IsUniformlySynchronousLeZeta.hasSynchronizingPairs_of_length_eq` and
  `FullChannel.exists_isUniformlySynchronousLeZeta_iff_of_length_eq`: Theorem 4.3, `η = ≤ζ`,
  (a) ⇒ (b) and the equivalence, restricted to stationary channels with `𝒫₀` whose outputs on
  finite words have the length of the input (`FullChannel.regroupsRight_leZeta`).

## Not covered: Theorem 4.3 (a) ⇒ (b) for `η = ≤ζ` in general

The source's proof regroups `u (x y) v` as `(u x)(y v)` and as `(u)(x)(y v)`. When `u` is
left-infinite and `v` right-infinite, the concatenation of p. 518 places the origin at the start
of the right-infinite factor, so these regroupings give the same bi-infinite word only up to a
shift (`AnySchema.Equiv`), by `|y|` for the output and by `|w₂|` for the input. Definition 3.2
compares the blocks at the times at which the whole word is received, so passing from
`(u)(x)(y v)` to `(u)(x y)(v)` changes these times by different amounts on the two sides when
`|y| ≠ |w₂|`, and even for stationary channels the source's argument does not transfer as
printed. When `|y| = |w₂|` stationarity repairs it, which gives the length-preserving case
above. Whether (a) ⇒ (b) holds for `η = ≤ζ` over all P-channels is left open; no
counterexample is known to us.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*}

namespace AnySchema

/-- The word schema is finite. -/
def IsFin : AnySchema α → Prop
  | ofSchema (.fin _) => True
  | _ => False

/-- The word schema is in `X^{≤ω}`: finite or right-infinite. -/
def IsLeOmega : AnySchema α → Prop
  | ofSchema _ => True
  | _ => False

/-- The word schema is in `X^{≤-ω}`: finite or left-infinite. -/
def IsLeNegOmega : AnySchema α → Prop
  | ofSchema (.fin _) => True
  | neg _ => True
  | _ => False

/-- The concatenation `u a v` [JurgensenKonstantinidis1997, p. 518] of `u ∈ X^{≤-ω}`, a finite
word `a` and `v ∈ X^{≤ω}` (`append₃_eq_glue`); a default value otherwise. -/
def glue : AnySchema α → List α → AnySchema α → AnySchema α
  | ofSchema (.fin b), a, ofSchema w => ofSchema (.fin (b ++ a) ++ w)
  | neg s, a, ofSchema (.fin c) => neg ((a ++ c).reverse ++ω s)
  | neg s, a, ofSchema (.inf t) =>
    bi fun i => if 0 ≤ i then t i.toNat else (a.reverse ++ω s) (-i - 1).toNat
  | _, _, _ => nil

theorem IsFin.isLeOmega {u : AnySchema α} (h : u.IsFin) : u.IsLeOmega := by
  rcases u with (_ | _) | _ | _ <;> trivial

theorem IsFin.isLeNegOmega {u : AnySchema α} (h : u.IsFin) : u.IsLeNegOmega := by
  rcases u with (_ | _) | _ | _ <;> trivial

private theorem neg_append_fin (s : ωSequence α) (a : List α) :
    append (neg s) (ofSchema (.fin a)) = some (neg (a.reverse ++ω s)) := by
  cases a <;> rfl

/-- `glue` is the concatenation of p. 518. -/
theorem append₃_eq_glue {u v : AnySchema α} (hu : u.IsLeNegOmega) (hv : v.IsLeOmega) (a : List α) :
    append₃ u (ofSchema (.fin a)) v = some (glue u a v) := by
  rcases u with (b | _) | s | _ <;> try exact hu.elim
  · rcases v with (c | t) | _ | _ <;> try exact hv.elim
    · rfl
    · rfl
  · rcases v with (c | t) | _ | _ <;> try exact hv.elim
    · simp only [append₃, neg_append_fin, Option.bind_some, glue, List.reverse_append,
        append_append_ωSequence]
    · simp only [append₃, neg_append_fin, Option.bind_some, glue]
      rfl

theorem glue_nil_nil (a : List α) : glue nil a nil = ofSchema (.fin a) := by
  simp [glue]

theorem glue_fin_left (b a : List α) {v : AnySchema α} (hv : v.IsLeOmega) :
    glue (ofSchema (.fin b)) a v = glue nil (b ++ a) v := by
  rcases v with (c | t) | _ | _ <;> first | exact hv.elim | simp [glue]

theorem glue_fin_right {u : AnySchema α} (hu : u.IsLeNegOmega) (a c : List α) :
    glue u a (ofSchema (.fin c)) = glue u (a ++ c) nil := by
  rcases u with (b | _) | s | _ <;> first | exact hu.elim | simp [glue]

/-- With an empty left context and a finite right context, `glue` is concatenation. -/
@[simp]
theorem glue_nil_fin (a b : List α) : glue nil a (ofSchema (.fin b)) = ofSchema (.fin (a ++ b)) :=
  by simp [glue]

/-- With a finite left context and an empty right context, `glue` is concatenation. -/
@[simp]
theorem glue_fin_nil (b a : List α) : glue (ofSchema (.fin b)) a nil = ofSchema (.fin (b ++ a)) :=
  by simp [glue]

/-- Regrouping a finite middle part to the left context. -/
theorem glue_append_left {u v : AnySchema α} (hu : u.IsLeNegOmega) (hv : v.IsLeOmega)
    (a b : List α) : glue u (a ++ b) v = glue (glue u a nil) b v := by
  rcases u with (c | _) | s | _ <;> try exact hu.elim
  · rcases v with (d | t) | _ | _ <;> first | exact hv.elim | simp [glue]
  · rcases v with (d | t) | _ | _ <;> try exact hv.elim
    · simp [glue, List.reverse_append, append_append_ωSequence]
    · simp [glue, List.reverse_append, append_append_ωSequence]

/-- Regrouping a finite middle part to the right context, when one context is finite. -/
theorem glue_append_right {u v : AnySchema α} (hu : u.IsLeNegOmega) (hv : v.IsLeOmega)
    (huv : u.IsFin ∨ v.IsFin) (a b : List α) : glue u (a ++ b) v = glue u a (glue nil b v) := by
  rcases u with (c | _) | s | _ <;> try exact hu.elim
  · rcases v with (d | t) | _ | _ <;> first | exact hv.elim | simp [glue]
  · rcases v with (d | t) | _ | _ <;> try exact hv.elim
    · simp [glue]
    · exact (huv.elim id id).elim

theorem isLeNegOmega_glue {u : AnySchema α} (hu : u.IsLeNegOmega) (a : List α) :
    (glue u a nil).IsLeNegOmega := by
  rcases u with (c | _) | s | _ <;> first | exact hu.elim | trivial

theorem isLeOmega_glue {v : AnySchema α} (hv : v.IsLeOmega) (a : List α) :
    (glue nil a v).IsLeOmega := by
  rcases v with (c | t) | _ | _ <;> first | exact hv.elim | trivial

theorem isFin_glue_left {u : AnySchema α} (hu : u.IsFin) (a : List α) :
    (glue u a nil).IsFin := by
  rcases u with (c | _) | s | _ <;> first | exact hu.elim | trivial

theorem isFin_glue_right {v : AnySchema α} (hv : v.IsFin) (a : List α) :
    (glue nil a v).IsFin := by
  rcases v with (c | t) | _ | _ <;> first | exact hv.elim | trivial

/-- A left context is determined by its concatenation with a finite word. -/
theorem glue_left_injective {u u' : AnySchema α} (hu : u.IsLeNegOmega) (hu' : u'.IsLeNegOmega)
    {a : List α} (h : glue u a nil = glue u' a nil) : u = u' := by
  rcases u with (c | _) | s | _ <;> try exact hu.elim
  all_goals rcases u' with (c' | _) | s' | _ <;> try exact hu'.elim
  all_goals simp only [glue, List.append_nil, WordSchema.append_nil, ofSchema.injEq,
    WordSchema.fin.injEq, reduceCtorEq, neg.injEq] at h
  · rw [List.append_cancel_right h]
  · rw [show s = s' from ωSequence.ext fun k => by
      have : (a.reverse ++ω s) (a.length + k) = (a.reverse ++ω s') (a.length + k) :=
        congrArg (· (a.length + k)) h
      rwa [get_append_right' (by simp), get_append_right' (by simp), List.length_reverse,
        Nat.add_sub_cancel_left] at this]

/-- A right context is determined by its concatenation with a finite word. -/
theorem glue_right_injective {v v' : AnySchema α} (hv : v.IsLeOmega) (hv' : v'.IsLeOmega)
    {a : List α} (h : glue nil a v = glue nil a v') : v = v' := by
  rcases v with (c | t) | _ | _ <;> try exact hv.elim
  all_goals rcases v' with (c' | t') | _ | _ <;> try exact hv'.elim
  all_goals simp only [glue, List.nil_append, ofSchema.injEq, WordSchema.fin_append_fin,
    WordSchema.fin_append_inf, WordSchema.fin.injEq, WordSchema.inf.injEq, reduceCtorEq] at h
  · rw [List.append_cancel_left h]
  · rw [show t = t' from ωSequence.ext fun k => by
      simpa using congrArg (· (a.length + k)) h]

/-- Word schemata other than bi-infinite ones are equivalent only to themselves. -/
theorem IsLeNegOmega.eq_of_equiv {u w : AnySchema α} (hu : u.IsLeNegOmega) (h : u.Equiv w) :
    u = w :=
  (equiv_iff_eq fun y hy => by subst hy; exact hu.elim).mp h

theorem IsLeOmega.eq_of_equiv {u w : AnySchema α} (hu : u.IsLeOmega) (h : u.Equiv w) : u = w :=
  (equiv_iff_eq fun y hy => by subst hy; exact hu.elim).mp h

/-- The shift by which regrouping `u (a b) v` as `u a (b v)` moves the origin, for `|b| = k`:
`k` if `u` is left-infinite and `v` right-infinite, and `0` otherwise. -/
private def regroupShift : AnySchema α → AnySchema α → ℕ → ℤ
  | neg _, ofSchema (.inf _), k => k
  | _, _, _ => 0

private theorem glue_bi_append (s t : ωSequence α) (a b : List α) (i : ℤ) :
    (if 0 ≤ i then t i.toNat else ((a ++ b).reverse ++ω s) (-i - 1).toNat) =
      if 0 ≤ i + b.length then (b ++ω t) (i + b.length).toNat
      else (a.reverse ++ω s) (-(i + b.length) - 1).toNat := by
  rw [List.reverse_append, append_append_ωSequence]
  split_ifs with h₁ h₂ h₂
  · rw [get_append_right' (by omega)]
    congr 1
    omega
  · omega
  · rw [get_append_left _ _ _ (by simp; omega), get_append_left _ _ _ (by omega),
      List.getElem_reverse]
    congr 1
    omega
  · rw [get_append_right' (by simp; omega), List.length_reverse]
    congr 1
    omega

/-- Regrouping `u (a b) v` as `u a (b v)` moves the origin by `regroupShift u v |b|`. -/
private theorem glue_append_atTime {u v : AnySchema α} (hu : u.IsLeNegOmega) (hv : v.IsLeOmega)
    (a b : List α) (n : ℤ) : (glue u (a ++ b) v).atTime n =
      (glue u a (glue nil b v)).atTime (n - regroupShift u v b.length) := by
  rcases u with (c | _) | s | _ <;> try exact hu.elim
  · rw [show regroupShift _ v b.length = 0 by rcases v with (_ | _) | _ | _ <;> rfl, sub_zero,
      glue_append_right hu hv (.inl trivial)]
  rcases v with (d | t) | _ | _ <;> try exact hv.elim
  · rw [show regroupShift (neg s) _ b.length = 0 from rfl, sub_zero,
      glue_append_right hu hv (.inr trivial)]
  refine Subtype.ext (funext fun i => ?_)
  simp only [atTime, toInst, glue, regroupShift, List.nil_append, WordSchema.fin_append_inf]
  rw [glue_bi_append]
  congr 3 <;> omega

/-- Regrouping `u (a b) v` as `u a (b v)` gives an equivalent word schema. -/
theorem glue_append_equiv {u v : AnySchema α} (hu : u.IsLeNegOmega) (hv : v.IsLeOmega)
    (a b : List α) : (glue u (a ++ b) v).Equiv (glue u a (glue nil b v)) :=
  Equiv.of_atTime_eq (glue_append_atTime hu hv a b 0)

end AnySchema

open AnySchema

/-- The finite word schemata. -/
def finSchemata : Set (AnySchema α) := {u | u.IsFin}

/-- The word schemata in `X^{≤ω}`. -/
def leOmegaSchemata : Set (AnySchema α) := {u | u.IsLeOmega}

/-- The word schemata in `X^{≤-ω}`. -/
def leNegOmegaSchemata : Set (AnySchema α) := {u | u.IsLeNegOmega}

namespace FullChannel

variable (γ : FullChannel α)

/-- [JurgensenKonstantinidis1997, Definition 3.2] for the factorization `(u)(a)(v)` of an output
and `(z₁)(p)(z₂)` of an input, with finite middle factors and outer factors `u, z₁ ∈ X^{≤-ω}`,
`v, z₂ ∈ X^{≤ω}`: the output is received for the input, and at all times at which this happens,
every block of consecutive output factors is received for the corresponding input block. -/
def IsAdmissibleFor₃ (u : AnySchema α) (a : List α) (v z₁ : AnySchema α) (p : List α)
    (z₂ : AnySchema α) : Prop :=
  glue u a v ∈ γ.outputs (glue z₁ p z₂) ∧ ∀ n n' : ℤ,
    γ ((glue u a v).atTime n') ((glue z₁ p z₂).atTime n) →
      γ (u.atTime n') (z₁.atTime n) ∧
      γ ((ofSchema (.fin a)).atTime n') ((ofSchema (.fin p)).atTime n) ∧
      γ (v.atTime n') (z₂.atTime n) ∧
      γ ((glue u a nil).atTime n') ((glue z₁ p nil).atTime n) ∧
      γ ((glue nil a v).atTime n') ((glue nil p z₂).atTime n)

/-- **[JurgensenKonstantinidis1997, Definition 4.2]** for left contexts `U`, right contexts `V`,
messages `Mle` (for `z₁ w` and `w z₂`) and `M` (for `u w' v` and `z₁ w z₂`): `K` is uniformly
synchronous with delay `n`: for every product `w` of `n` codewords, every finite output `w'` of
`γ` on `w` and all contexts `u ∈ U`, `v ∈ V` such that `u w' v` is an output of `γ` on a message
in `M`, there are contexts `z₁ ∈ U`, `z₂ ∈ V` with `z₁ w, w z₂ ∈ Mle`, `z₁ w z₂ ∈ M` and
`(u)(w')(v)` `γ`-admissible for `(z₁)(w)(z₂)`. -/
def IsUniformlySynchronousOn (U V Mle M : Set (AnySchema α)) (K : Set (List α)) (n : ℕ) :
    Prop :=
  ∀ L : List (List α), L.length = n → (∀ w ∈ L, w ∈ K) → ∀ w' : List α, ∀ u ∈ U, ∀ v ∈ V,
    ofSchema (.fin w') ∈ γ.outputs (ofSchema (.fin L.flatten)) →
      (∃ m ∈ M, glue u w' v ∈ γ.outputs m) →
        ∃ z₁ ∈ U, ∃ z₂ ∈ V, glue z₁ L.flatten nil ∈ Mle ∧ glue nil L.flatten z₂ ∈ Mle ∧
          glue z₁ L.flatten z₂ ∈ M ∧ γ.IsAdmissibleFor₃ u w' v z₁ L.flatten z₂

/-- **[JurgensenKonstantinidis1997, Definition 4.3]** for left contexts `U`, right contexts `V`
and messages `Mle`, `M` as in `IsUniformlySynchronousOn`: the pair `(x, y)` is synchronizing
for `K` if (1) `(x)(y)` is `γ`-admissible for `(w₁)(w₂)` for some finite messages `w₁`, `w₂`
over `K`, and (2) for all such `w₁`, `w₂` and all contexts `u ∈ U`, `v ∈ V` such that `u x y v`
is an output of `γ` on a message in `M`, there are contexts `z₁ ∈ U`, `z₂ ∈ V` with
`z₁ w₁, w₂ z₂ ∈ Mle`, `z₁ w₁ w₂ z₂ ∈ M` and `(u)(x y)(v)` `γ`-admissible for
`(z₁)(w₁ w₂)(z₂)`. Admissibility of `(x)(y)` for `(w₁)(w₂)` is that of finite factorizations,
for the part of `γ` on `𝓘(X^{≤ω})`. -/
def IsSynchronizingPairOn [Inhabited α] (U V Mle M : Set (AnySchema α)) (K : Set (List α))
    (x y : List α) : Prop :=
  (∃ w₁ w₂ : List α, .fin w₁ ∈ finMessages K ∧ .fin w₂ ∈ finMessages K ∧
      γ.toChannel.IsAdmissibleFor [x, y] [w₁, w₂]) ∧
    ∀ w₁ w₂ : List α, .fin w₁ ∈ finMessages K → .fin w₂ ∈ finMessages K →
      γ.toChannel.IsAdmissibleFor [x, y] [w₁, w₂] → ∀ u ∈ U, ∀ v ∈ V,
        (∃ m ∈ M, glue u (x ++ y) v ∈ γ.outputs m) →
          ∃ z₁ ∈ U, ∃ z₂ ∈ V, glue z₁ w₁ nil ∈ Mle ∧ glue nil w₂ z₂ ∈ Mle ∧
            glue z₁ (w₁ ++ w₂) z₂ ∈ M ∧ γ.IsAdmissibleFor₃ u (x ++ y) v z₁ (w₁ ++ w₂) z₂

/-- Statement (b) of **[JurgensenKonstantinidis1997, Theorem 4.3]** for the delay `n`: every
pair `(x, y)` such that `(x)(y)` is `γ`-admissible for `(w₁)(w₂)` with `w₁, w₂ ∈ S(Kⁿ)` is
synchronizing. -/
def HasSynchronizingPairsOn [Inhabited α] (U V Mle M : Set (AnySchema α)) (K : Set (List α))
    (n : ℕ) : Prop :=
  ∀ L₁ L₂ : List (List α), L₁.length = n → L₂.length = n → (∀ w ∈ L₁, w ∈ K) →
    (∀ w ∈ L₂, w ∈ K) → ∀ x y : List α,
      γ.toChannel.IsAdmissibleFor [x, y] [L₁.flatten, L₂.flatten] →
        γ.IsSynchronizingPairOn U V Mle M K x y

/-- [JurgensenKonstantinidis1997, Definition 4.2], `η = ≤-ω`. -/
def IsUniformlySynchronousLeNegOmega [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  γ.IsUniformlySynchronousOn leNegOmegaSchemata finSchemata (leNegOmegaMessages K)
    (leNegOmegaMessages K) K n

/-- [JurgensenKonstantinidis1997, Definition 4.2], `η = ≤ζ`. -/
def IsUniformlySynchronousLeZeta [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  γ.IsUniformlySynchronousOn leNegOmegaSchemata leOmegaSchemata (leZetaMessages K)
    (leZetaMessages K) K n

/-- Statement (b) of [JurgensenKonstantinidis1997, Theorem 4.3], `η = ≤-ω`. -/
def HasSynchronizingPairsLeNegOmega [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  γ.HasSynchronizingPairsOn leNegOmegaSchemata finSchemata (leNegOmegaMessages K)
    (leNegOmegaMessages K) K n

/-- Statement (b) of [JurgensenKonstantinidis1997, Theorem 4.3], `η = ≤ζ`. -/
def HasSynchronizingPairsLeZeta [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  γ.HasSynchronizingPairsOn leNegOmegaSchemata leOmegaSchemata (leZetaMessages K)
    (leZetaMessages K) K n

variable {γ}

/-! ### Admissible factorizations with three factors -/

/-- The output memberships contained in an admissible factorization with three factors. -/
theorem IsAdmissibleFor₃.mem_outputs {u : AnySchema α} {a : List α} {v z₁ : AnySchema α}
    {p : List α} {z₂ : AnySchema α} (h : γ.IsAdmissibleFor₃ u a v z₁ p z₂) :
    u ∈ γ.outputs z₁ ∧ ofSchema (.fin a) ∈ γ.outputs (ofSchema (.fin p)) ∧
      v ∈ γ.outputs z₂ ∧ glue u a nil ∈ γ.outputs (glue z₁ p nil) ∧
      glue nil a v ∈ γ.outputs (glue nil p z₂) ∧ glue u a v ∈ γ.outputs (glue z₁ p z₂) := by
  obtain ⟨⟨n, n', hn⟩, hb⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hb n n' hn
  exact ⟨⟨n, n', h₁⟩, ⟨n, n', h₂⟩, ⟨n, n', h₃⟩, ⟨n, n', h₄⟩, ⟨n, n', h₅⟩, ⟨n, n', hn⟩⟩

/-- Combining the admissible factorizations of steps (1), (2) and (3) of the proof of
[JurgensenKonstantinidis1997, Theorem 4.3] into one for `(u)(x y)(v)`, given the blocks of
the regrouped step (1) (`FullChannel.RegroupsRight`). -/
private theorem IsAdmissibleFor₃.append {u v z₁ z₂ : AnySchema α} {x y w₁ w₂ : List α}
    (hu : u.IsLeNegOmega) (hz₁ : z₁.IsLeNegOmega) (hv : v.IsLeOmega) (hz₂ : z₂.IsLeOmega)
    (hR : glue u (x ++ y) v ∈ γ.outputs (glue z₁ (w₁ ++ w₂) z₂) ∧ ∀ m m' : ℤ,
      γ ((glue u (x ++ y) v).atTime m') ((glue z₁ (w₁ ++ w₂) z₂).atTime m) →
        γ (u.atTime m') (z₁.atTime m) ∧
          γ ((glue nil (x ++ y) v).atTime m') ((glue nil (w₁ ++ w₂) z₂).atTime m))
    (hA₂ : γ.IsAdmissibleFor₃ (glue u x nil) y v (glue z₁ w₁ nil) w₂ z₂)
    (hA₃ : γ.IsAdmissibleFor₃ u x (ofSchema (.fin y)) z₁ w₁ (ofSchema (.fin w₂))) :
    γ.IsAdmissibleFor₃ u (x ++ y) v z₁ (w₁ ++ w₂) z₂ := by
  have e₂ := glue_append_left hu hv x y
  have e₂' := glue_append_left hz₁ hz₂ w₁ w₂
  have e₃ := glue_fin_right hu x y
  have e₃' := glue_fin_right hz₁ w₁ w₂
  have e₄ := glue_append_left hu (v := nil) trivial x y
  have e₄' := glue_append_left hz₁ (v := nil) trivial w₁ w₂
  refine ⟨hR.1, fun m m' hm => ?_⟩
  obtain ⟨h₁, h₅⟩ := hR.2 m m' hm
  obtain ⟨-, -, h₃, h₄, -⟩ := hA₂.2 m m' (by rwa [← e₂, ← e₂'])
  obtain ⟨-, -, -, -, h₂⟩ := hA₃.2 m m' (by rwa [e₃, e₃', e₄, e₄'])
  exact ⟨h₁, by simpa [glue] using h₂, h₃, by rwa [e₄, e₄'], h₅⟩

private theorem mem_outputs_toChannel {a b : List α} :
    WordSchema.fin a ∈ γ.toChannel.outputs (.fin b) ↔
      ofSchema (.fin a) ∈ γ.outputs (ofSchema (.fin b)) := by
  rw [outputs_toChannel]
  rfl

/-- Over messages `M` with pairwise disjoint sets of outputs up to equivalence, a left context is
determined by a common output of its concatenations with a finite word. -/
private theorem eq_of_glue_left {M : Set (AnySchema α)} (hK : γ.IsCorrectingOn M)
    {a b o : AnySchema α} {p : List α} (ha : a.IsLeNegOmega) (hb : b.IsLeNegOmega)
    (hma : glue a p nil ∈ M) (hmb : glue b p nil ∈ M) (hoa : o ∈ γ.outputs (glue a p nil))
    (hob : o ∈ γ.outputs (glue b p nil)) : a = b := by
  refine glue_left_injective ha hb ((isLeNegOmega_glue ha p).eq_of_equiv ?_)
  by_contra hne
  exact Set.disjoint_left.mp (hK _ hma _ hmb hne) hoa hob

/-- The right-hand version of `eq_of_glue_left`. -/
private theorem eq_of_glue_right {M : Set (AnySchema α)} (hK : γ.IsCorrectingOn M)
    {a b o : AnySchema α} {p : List α} (ha : a.IsLeOmega) (hb : b.IsLeOmega)
    (hma : glue nil p a ∈ M) (hmb : glue nil p b ∈ M) (hoa : o ∈ γ.outputs (glue nil p a))
    (hob : o ∈ γ.outputs (glue nil p b)) : a = b := by
  refine glue_right_injective ha hb ((isLeOmega_glue ha p).eq_of_equiv ?_)
  by_contra hne
  exact Set.disjoint_left.mp (hK _ hma _ hmb hne) hoa hob

/-- Over messages `M` with pairwise disjoint sets of outputs up to equivalence, a finite
message is determined by an output. -/
private theorem fin_eq_of_mem_outputs {M : Set (AnySchema α)} (hK : γ.IsCorrectingOn M)
    {a b : List α} {o : AnySchema α} (ha : ofSchema (.fin a) ∈ M) (hb : ofSchema (.fin b) ∈ M)
    (hoa : o ∈ γ.outputs (ofSchema (.fin a))) (hob : o ∈ γ.outputs (ofSchema (.fin b))) :
    a = b := by
  refine WordSchema.fin.inj (ofSchema.inj (IsLeNegOmega.eq_of_equiv trivial ?_))
  by_contra hne
  exact Set.disjoint_left.mp (hK _ ha _ hb hne) hoa hob

/-! ### Theorem 4.3 -/

/-- The context conditions of the proof of [JurgensenKonstantinidis1997, Theorem 4.3]: left
contexts `U ⊆ X^{≤-ω}` and right contexts `V ⊆ X^{≤ω}` that contain the finite words and are
closed under concatenation with finite words. -/
structure IsContextPair (U V : Set (AnySchema α)) : Prop where
  subset_left : U ⊆ leNegOmegaSchemata
  subset_right : V ⊆ leOmegaSchemata
  fin_mem_left : ∀ a, ofSchema (.fin a) ∈ U
  fin_mem_right : ∀ a, ofSchema (.fin a) ∈ V
  glue_mem_left : ∀ u ∈ U, ∀ a, glue u a nil ∈ U
  glue_mem_right : ∀ v ∈ V, ∀ a, glue nil a v ∈ V

/-- The step of the proof of [JurgensenKonstantinidis1997, Theorem 4.3] that regroups: if
`(u)(x)(y v)` is `γ`-admissible for `(z₁)(w₁)(w₂ z₂)` and `y` is an output on `w₂`, then the
whole word `u x y v` is received for `z₁ w₁ w₂ z₂`, and at all times at which this happens, `u`
is received for `z₁` and `x y v` for `w₁ w₂ z₂`. The source uses it without comment; it holds
when one side is finite (`FullChannel.regroupsRight_of_fin`), and for bi-infinite words it
needs the regrouping to move the origin by the same amount on both sides
(`FullChannel.regroupsRight_leZeta`). -/
def RegroupsRight (U V : Set (AnySchema α)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, ∀ z₁ ∈ U, ∀ z₂ ∈ V, ∀ x y w₁ w₂ : List α,
    ofSchema (.fin y) ∈ γ.outputs (ofSchema (.fin w₂)) →
      γ.IsAdmissibleFor₃ u x (glue nil y v) z₁ w₁ (glue nil w₂ z₂) →
        glue u (x ++ y) v ∈ γ.outputs (glue z₁ (w₁ ++ w₂) z₂) ∧ ∀ m m' : ℤ,
          γ ((glue u (x ++ y) v).atTime m') ((glue z₁ (w₁ ++ w₂) z₂).atTime m) →
            γ (u.atTime m') (z₁.atTime m) ∧
              γ ((glue nil (x ++ y) v).atTime m') ((glue nil (w₁ ++ w₂) z₂).atTime m)

/-- Regrouping is exact when one side of the contexts is finite. -/
theorem regroupsRight_of_fin {U V : Set (AnySchema α)} (hc : IsContextPair U V)
    (hfin : U ⊆ finSchemata ∨ V ⊆ finSchemata) : γ.RegroupsRight U V := by
  intro u hu v hv z₁ hz₁ z₂ hz₂ x y w₁ w₂ _ hA₁
  have hf := fun {u v} (hu : u ∈ U) (hv : v ∈ V) => hfin.imp (fun h => h hu) fun h => h hv
  have e₁ := glue_append_right (hc.subset_left hu) (hc.subset_right hv) (hf hu hv) x y
  have e₁' := glue_append_right (hc.subset_left hz₁) (hc.subset_right hz₂) (hf hz₁ hz₂) w₁ w₂
  have e₅ := glue_append_right (u := nil) trivial (hc.subset_right hv) (.inl trivial) x y
  have e₅' := glue_append_right (u := nil) trivial (hc.subset_right hz₂) (.inl trivial) w₁ w₂
  refine ⟨by rw [e₁, e₁']; exact hA₁.1, fun m m' hm => ?_⟩
  obtain ⟨h₁, -, -, -, h₅⟩ := hA₁.2 m m' (by rwa [← e₁, ← e₁'])
  exact ⟨h₁, by rwa [e₅, e₅']⟩

/-- Steps (3) and (4) of the proof of [JurgensenKonstantinidis1997, Theorem 4.3]: with the
contexts `z₁` of step (1) and `s₂` of step (2), the factorization `(u)(x y)(v)` is admissible
for `(z₁)(w₁ w₂)(s₂)`. -/
private theorem IsUniformlySynchronousOn.steps {U V M : Set (AnySchema α)}
    {K : Set (List α)} {n : ℕ} (hc : IsContextPair U V) (hreg : γ.RegroupsRight U V)
    (hMreg : ∀ z₁ ∈ U, ∀ z₂ ∈ V, ∀ a b, glue z₁ a (glue nil b z₂) ∈ M → glue z₁ (a ++ b) z₂ ∈ M)
    (hM : ∀ a, WordSchema.fin a ∈ finMessages K → ofSchema (.fin a) ∈ M)
    (hK : γ.IsCorrectingOn M) (h : γ.IsUniformlySynchronousOn U V M M K n)
    {L₁ L₂ : List (List α)} (h₁ : L₁.length = n) (h₂ : L₂.length = n) (hK₁ : ∀ w ∈ L₁, w ∈ K)
    (hK₂ : ∀ w ∈ L₂, w ∈ K) {x y : List α}
    (hx : ofSchema (.fin x) ∈ γ.outputs (ofSchema (.fin L₁.flatten)))
    (hy : ofSchema (.fin y) ∈ γ.outputs (ofSchema (.fin L₂.flatten)))
    (hxy : ofSchema (.fin (x ++ y)) ∈ γ.outputs (ofSchema (.fin (L₁.flatten ++ L₂.flatten))))
    {u v z₁ z₂ s₁ s₂ : AnySchema α} (hu : u ∈ U) (hv : v ∈ V) (hz₁U : z₁ ∈ U) (hz₂V : z₂ ∈ V)
    (hs₁U : s₁ ∈ U) (hs₂V : s₂ ∈ V) (hz₁ : glue z₁ L₁.flatten nil ∈ M)
    (hz₂ : glue nil L₁.flatten z₂ ∈ M) (hs₁ : glue s₁ L₂.flatten nil ∈ M)
    (hs₂ : glue nil L₂.flatten s₂ ∈ M) (hz : glue z₁ L₁.flatten z₂ ∈ M)
    (hA₁ : γ.IsAdmissibleFor₃ u x (glue nil y v) z₁ L₁.flatten z₂)
    (hA₂ : γ.IsAdmissibleFor₃ (glue u x nil) y v s₁ L₂.flatten s₂) :
    glue z₁ (L₁.flatten ++ L₂.flatten) s₂ ∈ M ∧
      γ.IsAdmissibleFor₃ u (x ++ y) v z₁ (L₁.flatten ++ L₂.flatten) s₂ := by
  have hU := hc.subset_left
  have hV := hc.subset_right
  have m₁₂ : WordSchema.fin (L₁.flatten ++ L₂.flatten) ∈ finMessages K :=
    ⟨L₁ ++ L₂, fun w hw => (List.mem_append.mp hw).elim (hK₁ w) (hK₂ w), by simp⟩
  have hL : ∀ u ∈ U, ∀ a b, glue u a (ofSchema (.fin b)) = glue (glue u a nil) b nil :=
    fun u hu a b => by rw [glue_fin_right (hU hu), glue_append_left (v := nil) (hU hu) trivial]
  obtain ⟨-, -, -, hux, hxyv, -⟩ := hA₁.mem_outputs
  obtain ⟨-, -, -, huxy, hyv, -⟩ := hA₂.mem_outputs
  -- Synchronizing at `x` inside `u x y` shows `s₁ = z₁ w₁`.
  obtain ⟨t₁, ht₁U, t₂, ht₂V, ht₁, ht₂, ht, hA₃⟩ := h L₁ h₁ hK₁ x u hu _ (hc.fin_mem_right y) hx
    ⟨_, hs₁, by rwa [hL u hu]⟩
  obtain ⟨-, -, -, hux', hxy', huxy'⟩ := hA₃.mem_outputs
  obtain rfl : t₁ = z₁ := eq_of_glue_left hK (hU ht₁U) (hU hz₁U) ht₁ hz₁ hux' hux
  obtain rfl : t₂ = ofSchema (.fin L₂.flatten) :=
    eq_of_glue_right hK (hV ht₂V) trivial ht₂ (by simpa using hM _ m₁₂) hxy' (by simpa using hxy)
  obtain rfl : s₁ = glue t₁ L₁.flatten nil :=
    eq_of_glue_left hK (hU hs₁U) (isLeNegOmega_glue (hU ht₁U) _) hs₁
      (by rwa [← hL t₁ ht₁U]) huxy (by rwa [hL u hu, hL t₁ ht₁U] at huxy')
  -- Synchronizing at `y` inside `x y v` shows `z₂ = w₂ s₂`.
  have hRn : ∀ v ∈ V, ∀ a b, glue (ofSchema (.fin a)) b v = glue nil a (glue nil b v) :=
    fun v hv a b => by
      rw [glue_fin_left a b (hV hv), glue_append_right (u := nil) trivial (hV hv) (.inl trivial)]
  obtain ⟨r₁, hr₁U, r₂, hr₂V, hr₁, hr₂, hr, hA₄⟩ := h L₂ h₂ hK₂ y _ (hc.fin_mem_left x) v hv
    hy ⟨_, hz₂, by rwa [hRn v hv]⟩
  obtain ⟨-, -, -, hxy'', hyv', hxyv'⟩ := hA₄.mem_outputs
  obtain rfl : r₁ = ofSchema (.fin L₁.flatten) :=
    eq_of_glue_left hK (hU hr₁U) trivial hr₁ (by simpa using hM _ m₁₂) hxy'' (by simpa using hxy)
  obtain rfl : r₂ = s₂ := eq_of_glue_right hK (hV hr₂V) (hV hs₂V) hr₂ hs₂ hyv' hyv
  obtain rfl : z₂ = glue nil L₂.flatten r₂ :=
    eq_of_glue_right hK (hV hz₂V) (isLeOmega_glue (hV hr₂V) _) hz₂ (by rwa [← hRn r₂ hr₂V])
      hxyv (by rwa [hRn v hv, hRn r₂ hr₂V] at hxyv')
  exact ⟨hMreg _ ht₁U _ hr₂V _ _ hz, IsAdmissibleFor₃.append (hU hu) (hU ht₁U) (hV hv) (hV hr₂V)
    (hreg u hu v hv t₁ ht₁U r₂ hr₂V x y _ _ hy hA₁) hA₂ hA₃⟩

/-- A step of (a) ⇒ (b) of [JurgensenKonstantinidis1997, Theorem 4.3]: the generic form of the
argument, which assumes the regrouping step of the source's proof (`FullChannel.RegroupsRight`)
as a hypothesis. For contexts `U`, `V` with `IsContextPair U V` and messages `M` that contain
the finite messages and are closed under that regrouping: if `K` is uniformly
synchronous with delay `n`, then every pair `(x, y)` with `(x)(y)` `γ`-admissible for
`(w₁)(w₂)`, `w₁, w₂ ∈ S(Kⁿ)`, is synchronizing. The source assumes a P-channel and a correcting
code; the proof, which follows the source's, uses only that messages in `M` that are not
equivalent have disjoint sets of outputs. -/
theorem IsUniformlySynchronousOn.hasSynchronizingPairsOn_of_regroupsRight [Inhabited α]
    {U V M : Set (AnySchema α)} {K : Set (List α)} {n : ℕ} (hc : IsContextPair U V)
    (hreg : γ.RegroupsRight U V)
    (hMreg : ∀ z₁ ∈ U, ∀ z₂ ∈ V, ∀ a b, glue z₁ a (glue nil b z₂) ∈ M → glue z₁ (a ++ b) z₂ ∈ M)
    (hM : ∀ a, WordSchema.fin a ∈ finMessages K → ofSchema (.fin a) ∈ M)
    (hK : γ.IsCorrectingOn M) (h : γ.IsUniformlySynchronousOn U V M M K n) :
    γ.HasSynchronizingPairsOn U V M M K n := by
  intro L₁ L₂ h₁ h₂ hK₁ hK₂ x y hA
  have m₁ : WordSchema.fin L₁.flatten ∈ finMessages K := ⟨L₁, hK₁, rfl⟩
  have m₂ : WordSchema.fin L₂.flatten ∈ finMessages K := ⟨L₂, hK₂, rfl⟩
  have hxy : ofSchema (.fin (x ++ y)) ∈ γ.outputs (ofSchema (.fin (L₁.flatten ++ L₂.flatten))) :=
    mem_outputs_toChannel.mp (by simpa using hA.1)
  refine ⟨⟨_, _, m₁, m₂, hA⟩, fun w₁ w₂ m₁' m₂' hA' u hu v hv huv => ?_⟩
  have hseg : ∀ {w₁ w₂ : List α}, γ.toChannel.IsAdmissibleFor [x, y] [w₁, w₂] →
      ofSchema (.fin x) ∈ γ.outputs (ofSchema (.fin w₁)) ∧
        ofSchema (.fin y) ∈ γ.outputs (ofSchema (.fin w₂)) := fun hA => by
    have h₀ := hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp)
    have h₁ := hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp)
    exact ⟨mem_outputs_toChannel.mp (by simpa using h₀),
      mem_outputs_toChannel.mp (by simpa using h₁)⟩
  obtain ⟨hx, hy⟩ := hseg hA
  obtain rfl := fin_eq_of_mem_outputs hK (hM _ m₁') (hM _ m₁) (hseg hA').1 hx
  obtain rfl := fin_eq_of_mem_outputs hK (hM _ m₂') (hM _ m₂) (hseg hA').2 hy
  -- Steps (1) and (2) of the source: synchronize at `x` and at `y`.
  obtain ⟨z₁, hz₁U, z₂, hz₂V, hz₁, hz₂, hz, hA₁⟩ := h L₁ h₁ hK₁ x u hu _
    (hc.glue_mem_right v hv y) hx (huv.imp fun _ ⟨hm, ho⟩ => ⟨hm, mem_outputs_of_equiv
      (glue_append_equiv (hc.subset_left hu) (hc.subset_right hv) x y) ho⟩)
  obtain ⟨s₁, hs₁U, s₂, hs₂V, hs₁, hs₂, -, hA₂⟩ := h L₂ h₂ hK₂ y _ (hc.glue_mem_left u hu x) v hv
    hy (by rwa [← glue_append_left (hc.subset_left hu) (hc.subset_right hv)])
  exact ⟨z₁, hz₁U, s₂, hs₂V, hz₁, hs₂, IsUniformlySynchronousOn.steps hc hreg hMreg hM hK h h₁ h₂
    hK₁ hK₂ hx hy hxy hu hv hz₁U hz₂V hs₁U hs₂V hz₁ hz₂ hs₁ hs₂ hz hA₁ hA₂⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, (b) ⇒ (a), for messages `M` that are closed
under concatenating finite messages on the side of a context: if every pair `(x, y)` that is
`γ`-admissible for a pair of products of `n` codewords is synchronizing, then `K` is uniformly
synchronous with delay `n + n`. The source assumes a P-channel; the proof uses only properties
`𝒫₁` and `𝒫₃` of the part of `γ` on `𝓘(X^{≤ω})`. -/
theorem HasSynchronizingPairsOn.isUniformlySynchronousOn [Inhabited α]
    {U V M : Set (AnySchema α)} {K : Set (List α)} {n : ℕ}
    (h₁ : γ.toChannel.HasAdmissibleFactorizations) (h₃ : γ.toChannel.EmptyToEmpty)
    (hMl : ∀ z ∈ U, ∀ a b, glue z a nil ∈ M → WordSchema.fin b ∈ finMessages K →
      glue z (a ++ b) nil ∈ M)
    (hMr : ∀ z ∈ V, ∀ a b, glue nil b z ∈ M → WordSchema.fin a ∈ finMessages K →
      glue nil (a ++ b) z ∈ M)
    (h : γ.HasSynchronizingPairsOn U V M M K n) :
    γ.IsUniformlySynchronousOn U V M M K (n + n) := by
  intro L hL hLK w' u hu v hv hw' huv
  have hK₁ : ∀ w ∈ L.take n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_take hw)
  have hK₂ : ∀ w ∈ L.drop n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_drop hw)
  have hl₁ : (L.take n).length = n := by simp [hL]
  have hl₂ : (L.drop n).length = n := by simp [hL]
  rw [← List.take_append_drop n L, List.flatten_append] at hw' ⊢
  obtain ⟨x, y, rfl, hA⟩ := Channel.exists_isAdmissibleFor_pair h₁ h₃
    (mem_outputs_toChannel.mpr hw')
  obtain ⟨z₁, hz₁U, z₂, hz₂V, hz₁, hz₂, hz, hA'⟩ := (h _ _ hl₁ hl₂ hK₁ hK₂ x y hA).2 _ _
    ⟨_, hK₁, rfl⟩ ⟨_, hK₂, rfl⟩ hA u hu v hv huv
  exact ⟨z₁, hz₁U, z₂, hz₂V, hMl z₁ hz₁U _ _ hz₁ ⟨_, hK₂, rfl⟩,
    hMr z₂ hz₂V _ _ hz₂ ⟨_, hK₁, rfl⟩, hz, hA'⟩

/-! ### Theorem 4.3 for `η = ≤-ω` -/

/-- Left-infinite-or-finite and finite contexts form a context pair. -/
theorem isContextPair_leNegOmega : IsContextPair (leNegOmegaSchemata : Set (AnySchema α))
    finSchemata where
  subset_left := fun _ h => h
  subset_right := fun _ h => IsFin.isLeOmega h
  fin_mem_left _ := trivial
  fin_mem_right _ := trivial
  glue_mem_left _ hu a := isLeNegOmega_glue hu a
  glue_mem_right _ hv a := isFin_glue_right hv a

private theorem fin_append_mem_finMessages {K : Set (List α)} {a b : List α}
    (ha : .fin a ∈ finMessages K) (hb : .fin b ∈ finMessages K) :
    WordSchema.fin (a ++ b) ∈ finMessages K := by
  obtain ⟨A, hA, hA'⟩ := ha
  obtain ⟨B, hB, hB'⟩ := hb
  refine ⟨A ++ B, fun w hw => (List.mem_append.mp hw).elim (hA w) (hB w), ?_⟩
  rw [List.flatten_append, ← WordSchema.fin.inj hA', ← WordSchema.fin.inj hB']

private theorem fin_mem_leNegOmegaMessages_iff [Inhabited α] {K : Set (List α)} {a : List α} :
    ofSchema (.fin a) ∈ leNegOmegaMessages K ↔ .fin a ∈ finMessages K := by
  refine ⟨fun h => ?_, fun h => .inl ⟨_, h, rfl⟩⟩
  rcases h with ⟨y, hy, hy'⟩ | ⟨ls, -, h⟩
  · rwa [← ofSchema.inj hy']
  · cases h

private theorem neg_mem_leNegOmegaMessages_iff [Inhabited α] {K : Set (List α)}
    {s : ωSequence α} : neg s ∈ leNegOmegaMessages K ↔ neg s ∈ negOmegaMessages K := by
  refine ⟨fun h => ?_, .inr⟩
  rcases h with ⟨y, -, hy'⟩ | h
  · cases hy'
  · exact h

/-- Prepending a finite message to a left-infinite message gives a left-infinite message. -/
private theorem neg_mem_negOmegaMessages [Inhabited α] {K : Set (List α)} (hK : [] ∉ K)
    {s : ωSequence α} (hs : neg s ∈ negOmegaMessages K) {b : List α}
    (hb : .fin b ∈ finMessages K) : neg (b.reverse ++ω s) ∈ negOmegaMessages K := by
  obtain ⟨ls, hls, h⟩ := hs
  obtain ⟨B, hB, hB'⟩ := hb
  obtain rfl := neg.inj h
  obtain rfl := WordSchema.fin.inj hB'
  refine ⟨B.reverse ++ω ls, fun k => ?_, ?_⟩
  · rcases lt_or_ge k B.reverse.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact hB _ (List.mem_reverse.mp (List.getElem_mem hk))
    · rw [get_append_right' hk]
      exact hls _
  · have e : (⟨fun k => ((B.reverse ++ω ls) k).reverse⟩ : ωSequence (List α)) =
        B.reverse.map List.reverse ++ω ⟨fun k => (ls k).reverse⟩ :=
      map_append_ωSequence List.reverse B.reverse ls
    rw [e, ωSequence.flatten_appendωSequence, List.reverse_flatten, List.map_reverse]
    · simp only [List.mem_map, List.mem_reverse]
      rintro _ ⟨w, hw, rfl⟩
      simpa using ne_of_mem_of_not_mem (hB w hw) hK
    · exact fun k => by simpa using ne_of_mem_of_not_mem (hls k) hK

private theorem glue_mem_leNegOmegaMessages [Inhabited α] {K : Set (List α)} (hK : [] ∉ K)
    {z : AnySchema α} (hz : z.IsLeNegOmega) (a b : List α)
    (h : glue z a nil ∈ leNegOmegaMessages K) (hb : .fin b ∈ finMessages K) :
    glue z (a ++ b) nil ∈ leNegOmegaMessages K := by
  rcases z with (c | _) | s | _ <;> try exact hz.elim
  · simp only [glue_fin_nil, fin_mem_leNegOmegaMessages_iff, ← List.append_assoc] at h ⊢
    exact fin_append_mem_finMessages h hb
  · simp only [glue, List.append_nil, neg_mem_leNegOmegaMessages_iff, List.reverse_append]
      at h ⊢
    rw [append_append_ωSequence]
    exact neg_mem_negOmegaMessages hK h hb

private theorem glue_mem_leNegOmegaMessages' [Inhabited α] {K : Set (List α)}
    {z : AnySchema α} (hz : z.IsFin) (a b : List α)
    (h : glue nil b z ∈ leNegOmegaMessages K) (ha : .fin a ∈ finMessages K) :
    glue nil (a ++ b) z ∈ leNegOmegaMessages K := by
  rcases z with (c | _) | s | _ <;> try exact hz.elim
  simp only [glue_nil_fin, fin_mem_leNegOmegaMessages_iff, List.append_assoc] at h ⊢
  exact fin_append_mem_finMessages ha h

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤-ω`, (a) ⇒ (b). The source assumes a
P-channel and a `(γ, ≤-ω)`-correcting code; the proof uses only that finite or left-infinite
messages over `K` that are different have disjoint sets of outputs, the second part of
`FullChannel.IsLeNegOmegaCorrecting`. -/
theorem IsUniformlySynchronousLeNegOmega.hasSynchronizingPairsLeNegOmega [Inhabited α]
    {K : Set (List α)} {n : ℕ} (hK : γ.IsCorrectingOn (leNegOmegaMessages K))
    (h : γ.IsUniformlySynchronousLeNegOmega K n) : γ.HasSynchronizingPairsLeNegOmega K n :=
  IsUniformlySynchronousOn.hasSynchronizingPairsOn_of_regroupsRight isContextPair_leNegOmega
    (regroupsRight_of_fin isContextPair_leNegOmega (.inr fun _ h => h))
    (fun _ hz₁ _ hz₂ a b h => by rwa [glue_append_right hz₁ (IsFin.isLeOmega hz₂) (.inr hz₂)])
    (fun _ h => .inl ⟨_, h, rfl⟩) hK h

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤-ω`, (b) ⇒ (a), with the delay
`n + n`. The source assumes a P-channel and a `(γ, ≤-ω)`-correcting code `K ⊆ X⁺`; the proof
uses only properties `𝒫₁` and `𝒫₃` of the part of `γ` on `𝓘(X^{≤ω})` and that `K` does not
contain the empty word. -/
theorem HasSynchronizingPairsLeNegOmega.isUniformlySynchronousLeNegOmega [Inhabited α]
    (h₁ : γ.toChannel.HasAdmissibleFactorizations) (h₃ : γ.toChannel.EmptyToEmpty)
    {K : Set (List α)} (hK : [] ∉ K) {n : ℕ} (h : γ.HasSynchronizingPairsLeNegOmega K n) :
    γ.IsUniformlySynchronousLeNegOmega K (n + n) :=
  HasSynchronizingPairsOn.isUniformlySynchronousOn h₁ h₃
    (fun _ hz => glue_mem_leNegOmegaMessages hK hz)
    (fun _ hz => glue_mem_leNegOmegaMessages' hz) h

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤-ω`: if `K` does not contain the
empty word and different finite or left-infinite messages over `K` have disjoint sets of
outputs, as for every `(γ, ≤-ω)`-correcting code, then `K` is uniformly `(γ, ≤-ω)`-synchronous
if and only if, for some `n`, every pair `(x, y)` with `(x)(y)` `γ`-admissible for `(w₁)(w₂)`,
`w₁, w₂ ∈ S(Kⁿ)`, is `(γ, ≤-ω)`-synchronizing. The source assumes that `γ` is a P-channel; the
proof uses only properties `𝒫₁` and `𝒫₃` of the part of `γ` on `𝓘(X^{≤ω})`. -/
theorem exists_isUniformlySynchronousLeNegOmega_iff [Inhabited α]
    (h₁ : γ.toChannel.HasAdmissibleFactorizations) (h₃ : γ.toChannel.EmptyToEmpty)
    {K : Set (List α)} (hK₀ : [] ∉ K) (hK : γ.IsCorrectingOn (leNegOmegaMessages K)) :
    (∃ n, γ.IsUniformlySynchronousLeNegOmega K n) ↔ ∃ n, γ.HasSynchronizingPairsLeNegOmega K n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.hasSynchronizingPairsLeNegOmega hK⟩,
    fun ⟨n, h⟩ => ⟨n + n, h.isUniformlySynchronousLeNegOmega h₁ h₃ hK₀⟩⟩

/-! ### Theorem 4.3 for `η = ≤ζ`, (b) ⇒ (a) -/

private theorem mem_leZetaMessages_iff_of_isLeNegOmega [Inhabited α] {K : Set (List α)}
    {u : AnySchema α} (hu : u.IsLeNegOmega) :
    u ∈ leZetaMessages K ↔ u ∈ leNegOmegaMessages K := by
  rcases u with (c | t) | s | y <;> try exact hu.elim
  · constructor
    · rintro ((⟨w, hw, h⟩ | ⟨ls, -, h⟩) | ⟨y, -, h⟩)
      · obtain rfl := ofSchema.inj h
        rcases hw with hw | ⟨ls, -, h'⟩
        · exact .inl ⟨_, hw, rfl⟩
        · cases h'
      · cases h
      · cases h
    · rintro (⟨w, hw, h⟩ | ⟨ls, -, h⟩)
      · exact .inl (.inl ⟨w, .inl hw, h⟩)
      · cases h
  · constructor
    · rintro ((⟨w, -, h⟩ | h) | ⟨y, -, h⟩)
      · cases h
      · exact .inr h
      · cases h
    · rintro (⟨w, -, h⟩ | h)
      · cases h
      · exact .inl (.inr h)

private theorem ofSchema_mem_leZetaMessages_iff [Inhabited α] {K : Set (List α)}
    {w : WordSchema α} : ofSchema w ∈ leZetaMessages K ↔ w ∈ finMessages K ∪ omegaMessages K := by
  constructor
  · rintro ((⟨w', hw, h⟩ | ⟨ls, -, h⟩) | ⟨y, -, h⟩)
    · rwa [← ofSchema.inj h]
    · cases h
    · cases h
  · exact fun h => .inl (.inl ⟨w, h, rfl⟩)

/-- Prepending a finite message to a right-infinite message gives a right-infinite message. -/
private theorem inf_mem_omegaMessages [Inhabited α] {K : Set (List α)} (hK : [] ∉ K)
    {t : ωSequence α} (ht : WordSchema.inf t ∈ omegaMessages K) {a : List α}
    (ha : .fin a ∈ finMessages K) : WordSchema.inf (a ++ω t) ∈ omegaMessages K := by
  obtain ⟨ls, hls, h⟩ := ht
  obtain ⟨A, hA, hA'⟩ := ha
  obtain rfl := WordSchema.inf.inj h
  obtain rfl := WordSchema.fin.inj hA'
  refine ⟨A ++ω ls, fun k => ?_, ?_⟩
  · rcases lt_or_ge k A.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact hA _ (List.getElem_mem hk)
    · rw [get_append_right' hk]
      exact hls _
  · rw [ωSequence.flatten_appendωSequence (fun w hw => ne_of_mem_of_not_mem (hA w hw) hK)
      (fun k => ne_of_mem_of_not_mem (hls k) hK)]

private theorem glue_mem_leZetaMessages_right [Inhabited α] {K : Set (List α)} (hK : [] ∉ K)
    {z : AnySchema α} (hz : z.IsLeOmega) (a b : List α)
    (h : glue nil b z ∈ leZetaMessages K) (ha : .fin a ∈ finMessages K) :
    glue nil (a ++ b) z ∈ leZetaMessages K := by
  rcases z with (c | t) | s | _ <;> try exact hz.elim
  · simp only [glue_nil_fin, ofSchema_mem_leZetaMessages_iff, List.append_assoc] at h ⊢
    rcases h with h | ⟨ls, -, h⟩
    · exact .inl (fin_append_mem_finMessages ha h)
    · cases h
  · simp only [glue, List.nil_append, WordSchema.fin_append_inf, ofSchema_mem_leZetaMessages_iff]
      at h ⊢
    rcases h with ⟨L, -, h⟩ | h
    · cases h
    · rw [append_append_ωSequence]
      exact .inr (inf_mem_omegaMessages hK h ha)

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤ζ`, (b) ⇒ (a), with the delay
`n + n`. The source assumes a P-channel and a `(γ, ≤ζ)`-correcting code `K ⊆ X⁺`; the proof uses
only properties `𝒫₁` and `𝒫₃` of the part of `γ` on `𝓘(X^{≤ω})` and that `K` does not contain
the empty word. Unlike (a) ⇒ (b), this direction does not regroup the factors. -/
theorem HasSynchronizingPairsLeZeta.isUniformlySynchronousLeZeta [Inhabited α]
    (h₁ : γ.toChannel.HasAdmissibleFactorizations) (h₃ : γ.toChannel.EmptyToEmpty)
    {K : Set (List α)} (hK : [] ∉ K) {n : ℕ} (h : γ.HasSynchronizingPairsLeZeta K n) :
    γ.IsUniformlySynchronousLeZeta K (n + n) :=
  HasSynchronizingPairsOn.isUniformlySynchronousOn h₁ h₃
    (fun _ hz a b hm hb => by
      rw [mem_leZetaMessages_iff_of_isLeNegOmega (isLeNegOmega_glue hz _)] at hm ⊢
      exact glue_mem_leNegOmegaMessages hK hz a b hm hb)
    (fun _ hz => glue_mem_leZetaMessages_right hK hz) h

/-! ### Theorem 4.3 for `η = ≤ζ`, (a) ⇒ (b), for stationary length-preserving channels -/

/-- Left-infinite-or-finite and right-infinite-or-finite contexts form a context pair. -/
theorem isContextPair_leZeta :
    IsContextPair (leNegOmegaSchemata : Set (AnySchema α)) leOmegaSchemata where
  subset_left := fun _ h => h
  subset_right := fun _ h => h
  fin_mem_left _ := trivial
  fin_mem_right _ := trivial
  glue_mem_left _ hu a := isLeNegOmega_glue hu a
  glue_mem_right _ hv a := isLeOmega_glue hv a

private theorem regroupShift_eq {u v z₁ z₂ : AnySchema α} {y w : List α}
    (hu : u.IsLeNegOmega) (hv : v.IsLeOmega) (hz₁ : z₁.IsLeNegOmega) (hz₂ : z₂.IsLeOmega)
    (h₁ : SameIndex u z₁) (h₂ : SameIndex (glue nil y v) (glue nil w z₂))
    (hl : y.length = w.length) : regroupShift u v y.length = regroupShift z₁ z₂ w.length := by
  rcases u with (_ | _) | _ | _ <;> try exact hu.elim
  all_goals rcases z₁ with (_ | _) | _ | _ <;> try exact hz₁.elim
  all_goals try exact h₁.elim
  all_goals rcases v with (_ | _) | _ | _ <;> try exact hv.elim
  all_goals rcases z₂ with (_ | _) | _ | _ <;> try exact hz₂.elim
  all_goals try exact h₂.elim
  all_goals simp [regroupShift, hl]

/-- For a stationary channel with `𝒫₀` whose outputs on finite words have the length of the
input, the regrouping step of the proof of [JurgensenKonstantinidis1997, Theorem 4.3] holds for
all contexts in `X^{≤-ω}` and `X^{≤ω}`: regrouping moves the origin by `|y|` on the output side
and by `|w₂|` on the input side, and these agree. -/
theorem regroupsRight_leZeta (hst : γ.IsStationary) (h₀ : γ.PreservesFiniteness)
    (hlen : ∀ a b : List α, ofSchema (.fin a) ∈ γ.outputs (ofSchema (.fin b)) →
      a.length = b.length) :
    γ.RegroupsRight leNegOmegaSchemata leOmegaSchemata := by
  intro u hu v hv z₁ hz₁ z₂ hz₂ x y w₁ w₂ hy hA₁
  obtain ⟨hu₁, -, hv₁, -, -, -⟩ := hA₁.mem_outputs
  have hk := regroupShift_eq hu hv hz₁ hz₂ (h₀ _ _ hu₁) (h₀ _ _ hv₁) (hlen _ _ hy)
  have eW := glue_append_atTime hu hv x y
  have eZ := glue_append_atTime hz₁ hz₂ w₁ w₂
  have e₅ := glue_append_right (u := nil) trivial hv (.inl trivial) x y
  have e₅' := glue_append_right (u := nil) trivial hz₂ (.inl trivial) w₁ w₂
  rw [hk] at eW
  refine ⟨?_, fun m m' hm => ?_⟩
  · obtain ⟨n, n', h⟩ := hA₁.1
    refine ⟨n + regroupShift z₁ z₂ w₂.length, n' + regroupShift z₁ z₂ w₂.length, ?_⟩
    rwa [eW, eZ, add_sub_cancel_right, add_sub_cancel_right]
  rw [eW, eZ] at hm
  obtain ⟨h₁, -, -, -, h₅⟩ := hA₁.2 _ _ hm
  rw [hst, sub_sub_sub_cancel_right] at h₁ h₅
  rw [e₅, e₅']
  exact ⟨(hst _ _ _ _).mpr h₁, (hst _ _ _ _).mpr h₅⟩

/-- Original: the hypotheses of `regroupsRight_leZeta` hold for the noiseless channel, so the
regrouping step holds there for all contexts. -/
theorem regroupsRight_leZeta_noiseless :
    (noiseless α).RegroupsRight leNegOmegaSchemata leOmegaSchemata :=
  regroupsRight_leZeta isStationary_noiseless preservesFiniteness_noiseless fun a b h => by
    rw [outputs_noiseless] at h
    exact congrArg List.length (WordSchema.fin.inj (ofSchema.inj (IsLeNegOmega.eq_of_equiv
      trivial h)))

private theorem mem_leZetaMessages_of_equiv [Inhabited α] {K : Set (List α)}
    {u w : AnySchema α} (hu : u ∈ leZetaMessages K) (h : u.Equiv w) : w ∈ leZetaMessages K := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, hj⟩
  · exact hu
  rcases hu with ((⟨_, -, h⟩ | ⟨_, -, h⟩) | ⟨y₀, ⟨φ, hφ, j₀, hj₀⟩, h⟩)
  · cases h
  · cases h
  obtain rfl := bi.inj h
  exact .inr ⟨y', ⟨φ, hφ, j + j₀, fun i => by rw [hj₀, hj, add_assoc]⟩, rfl⟩

/-- A restricted case of [JurgensenKonstantinidis1997, Theorem 4.3], `η = ≤ζ`, (a) ⇒ (b), after
the source's proof: only for stationary channels with `𝒫₀` whose outputs on finite words have
the length of the input. If `K` is uniformly `(γ, ≤ζ)`-synchronous with delay `n`, then every
pair `(x, y)` with `(x)(y)` `γ`-admissible for `(w₁)(w₂)`, `w₁, w₂ ∈ S(Kⁿ)`, is
`(γ, ≤ζ)`-synchronizing. The source assumes a P-channel and a
`(γ, ≤ζ)`-correcting code; this version replaces the P-channel by the three conditions on `γ`,
which make the source's regrouping valid for bi-infinite words (`regroupsRight_leZeta`), and uses
of the code only that different messages in `S(K^{≤ζ})` have disjoint output sets up to `∼`.
A P-channel is stationary (Definition 3.3) but need not preserve the lengths of finite words
(insertion and deletion channels do not), so this is a restricted case of the source's
statement. -/
theorem IsUniformlySynchronousLeZeta.hasSynchronizingPairs_of_length_eq [Inhabited α]
    (hst : γ.IsStationary) (h₀ : γ.PreservesFiniteness)
    (hlen : ∀ a b : List α, ofSchema (.fin a) ∈ γ.outputs (ofSchema (.fin b)) →
      a.length = b.length)
    {K : Set (List α)} {n : ℕ} (hK : γ.IsCorrectingOn (leZetaMessages K))
    (h : γ.IsUniformlySynchronousLeZeta K n) : γ.HasSynchronizingPairsLeZeta K n :=
  IsUniformlySynchronousOn.hasSynchronizingPairsOn_of_regroupsRight isContextPair_leZeta
    (regroupsRight_leZeta hst h₀ hlen)
    (fun _ hz₁ _ hz₂ a b h => mem_leZetaMessages_of_equiv h (glue_append_equiv hz₁ hz₂ a b).symm)
    (fun _ h => .inl (.inl ⟨_, .inl h, rfl⟩)) hK h

/-- A restricted case of [JurgensenKonstantinidis1997, Theorem 4.3], `η = ≤ζ`: only for
stationary channels with `𝒫₀`, `𝒫₁` and `𝒫₃` (of the part on `𝓘(X^{≤ω})`) whose outputs on
finite words have the length of the input, and codes with `[] ∉ K` whose different messages in
`S(K^{≤ζ})` have disjoint output sets up to `∼`. A P-channel is stationary (Definition 3.3) but
need not preserve the lengths of finite words (insertion and deletion channels do not), so this is
a restricted case of the source's statement. -/
theorem exists_isUniformlySynchronousLeZeta_iff_of_length_eq [Inhabited α]
    (hst : γ.IsStationary) (h₀ : γ.PreservesFiniteness)
    (h₁ : γ.toChannel.HasAdmissibleFactorizations) (h₃ : γ.toChannel.EmptyToEmpty)
    (hlen : ∀ a b : List α, ofSchema (.fin a) ∈ γ.outputs (ofSchema (.fin b)) →
      a.length = b.length)
    {K : Set (List α)} (hK₀ : [] ∉ K) (hK : γ.IsCorrectingOn (leZetaMessages K)) :
    (∃ n, γ.IsUniformlySynchronousLeZeta K n) ↔ ∃ n, γ.HasSynchronizingPairsLeZeta K n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.hasSynchronizingPairs_of_length_eq hst h₀ hlen hK⟩,
    fun ⟨n, h⟩ => ⟨n + n, h.isUniformlySynchronousLeZeta h₁ h₃ hK₀⟩⟩

end FullChannel

end Cslib.Language
