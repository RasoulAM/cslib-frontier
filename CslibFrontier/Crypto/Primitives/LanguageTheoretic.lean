/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.LanguageTheoretic.MorphismCode
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
public import CslibFrontier.Foundations.Computability.ThueRewriting

import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Tactic.SuppCases

/-!
# Language-theoretic public-key cryptosystems

This module formalizes the algebraic and correctness foundations of the language-theoretic
public-key cryptosystems surveyed in Chapter 11 of Volume 2 of the *Handbook of Formal Languages*
([Niemi1997], pp. 507–524), matching them directly to `Cslib.Crypto.PKE`,
`Cslib.Crypto.PRF.IsPrefixFreeEncoding`, `Language.Hom`, and `Cslib.StringRewriting`.

Computational security assumptions are kept strictly separate from algebraic correctness. Rather
than claiming proven IND-CPA or one-way security—for example, [Kari1989] proves NP-hardness of
finding a standard decryption key via preprocessing for the Salomaa–Yu iterated-morphism
system alongside ciphertext text-growth analysis, rather than establishing IND-CPA security—we
prove exact decryption correctness (`PKE.Correct`) alongside the exact algebraic
CPA-distinguishing barrier: any decider for the public word-choice problem—and in particular any
weak key whose public rewriting system is itself length-reducing and Church–Rosser—achieves CPA
advantage `1` in `PKE.cpaExperiment`.

## Main definitions

* `Cslib.Crypto.LanguageTheoretic.ThuePublicKey`,
  `Cslib.Crypto.LanguageTheoretic.ThueSecretKey`,
  `Cslib.Crypto.LanguageTheoretic.ThueSecretKey.decrypt`: public and secret key records for
  string-rewriting bit encryption ([WagnerMagyarik1985]; [Oleshchuk1995]; surveyed in [Niemi1997]).
* `Cslib.Crypto.LanguageTheoretic.randomRewriteStep`,
  `Cslib.Crypto.LanguageTheoretic.randomRewriteWalk`: executable probabilistic bidirectional
  rewriting walks in `ProbComp`.
* `Cslib.Crypto.LanguageTheoretic.thuePKE`: the `Cslib.Crypto.PKE` instantiation for
  string-rewriting bit encryption.
* `Cslib.Crypto.LanguageTheoretic.wordChoiceAdversary`: a `TwoStage` CPA adversary built from a
  public word-choice decider.
* `Cslib.Crypto.LanguageTheoretic.MorphismPublicKey`,
  `Cslib.Crypto.LanguageTheoretic.MorphismSecretKey`,
  `Cslib.Crypto.LanguageTheoretic.morphismPKE`: DT0L iterated-morphism public-key encryption with
  a projection-invariant trapdoor ([SalomaaYu1986]; [Kari1989]; surveyed in [Niemi1997]).
* `Cslib.Crypto.LanguageTheoretic.wagnerMagyarikExampleKey`,
  `Cslib.Crypto.LanguageTheoretic.oleshchukExampleKey`,
  `Cslib.Crypto.LanguageTheoretic.dt0lExampleKey`: concrete verified key instances exercising
  non-confluent public presentations, hidden free-group cancellations, and non-commuting expanding
  DT0L morphisms.

## Main results

* `Cslib.Crypto.LanguageTheoretic.ThueSecretKey.decrypt_of_thueCong`,
  `Cslib.Crypto.LanguageTheoretic.thuePKE_correct`: exact decryption correctness (`PKE.Correct`)
  for any rewriting sampler supported inside the public Thue congruence class, specialized to
  `randomRewriteWalk` in `thuePKE_randomRewriteWalk_correct`.
* `Cslib.Crypto.LanguageTheoretic.cpaAdvantage_thuePKE_eq_one_of_wordChoiceDecider`,
  `Cslib.Crypto.LanguageTheoretic.cpaAdvantage_thuePKE_eq_one_of_public_churchRosser`: any
  decider for the public word-choice problem—and in particular a length-reducing Church–Rosser
  public rule list on the key generator's support—gives CPA advantage `1` in `PKE.cpaExperiment`.
* `Cslib.Crypto.LanguageTheoretic.morphismPKE_correct`: exact `PKE.Correct` for DT0L
  projection-invariant encryption under any control-word distribution.
* `Cslib.Crypto.LanguageTheoretic.isPrefixFreeEncoding_injective_lift`: bridges Frontier's
  `Cslib.Crypto.PRF.IsPrefixFreeEncoding` to injectivity of `Language.Hom.lift`.

## Scope

* Covered from [Niemi1997] (Vol. 2, Ch. 11, pp. 507–524): coding and unique-decipherability
  interfaces for word morphisms (`CslibFrontier.Crypto.Primitives.LanguageTheoretic.MorphismCode`
  and `isPrefixFreeEncoding_injective_lift`), Wagner–Magyarik homomorphic word-problem encryption
  ([WagnerMagyarik1985]), Salomaa–Yu projection-invariant DT0L iterated-morphism encryption
  ([SalomaaYu1986]), and Oleshchuk Church–Rosser string-rewriting encryption ([Oleshchuk1995]).
* Deliberately deferred from [Niemi1997]: other formal-language and grammar-based cryptosystems
  surveyed in the chapter, key-finding complexity and ciphertext text-growth analyses (including
  [Kari1989]'s NP-hardness of finding a standard decryption key via preprocessing and polynomial
  text-growth criteria), general word-problem undecidability reductions, and language-theoretic
  cryptographic protocols and interactive aspects.
* No unproven computational hardness assumption is asserted; CPA security is linked explicitly to
  the hardness of the public word-choice problem via `wordChoiceAdversary`.

## References

* [R. V. Book and F. Otto, *String-Rewriting Systems*][BookOtto1993]
* [J. Kari, *Observations Concerning a Public-Key Cryptosystem Based on Iterated
  Morphisms*][Kari1989]
* [V. Niemi, *Cryptology: Language-Theoretic Aspects*][Niemi1997]
* [V. A. Oleshchuk, *On Public-Key Cryptosystem Based on Church-Rosser String-Rewriting
  Systems*][Oleshchuk1995]
* [A. Salomaa and S. Yu, *On a Public-Key Cryptosystem Based on Iterated Morphisms and
  Substitutions*][SalomaaYu1986]
* [N. R. Wagner and M. R. Magyarik, *A Public-Key Cryptosystem Based on the Word
  Problem*][WagnerMagyarik1985]
-/

public section

namespace Cslib.Crypto.LanguageTheoretic

open Cslib.PostCorrespondence Cslib.StringRewriting Probability Relation

/-! ### String-rewriting public-key bit encryption (Wagner–Magyarik & Oleshchuk) -/

section ThuePKE

/-- Public key for a string-rewriting bit-encryption scheme ([WagnerMagyarik1985];
[Oleshchuk1995]; surveyed in [Niemi1997]): a finite public rule list and two public representative
words for bits `false` and `true`. -/
structure ThuePublicKey (α : Type) where
  /-- Public semi-Thue rewriting rules used to scramble plaintext representatives. -/
  pubRules : List (Domino α)
  /-- Public representative word encoding bit `false`. -/
  word0 : List α
  /-- Public representative word encoding bit `true`. -/
  word1 : List α

/-- Select the public representative word for a plaintext bit `b`. -/
@[expose] def ThuePublicKey.bitWord {α : Type} (pk : ThuePublicKey α) (b : Bool) : List α :=
  if b then pk.word1 else pk.word0

@[simp] theorem ThuePublicKey.bitWord_false {α : Type} (pk : ThuePublicKey α) :
    pk.bitWord false = pk.word0 := rfl

@[simp] theorem ThuePublicKey.bitWord_true {α : Type} (pk : ThuePublicKey α) :
    pk.bitWord true = pk.word1 := rfl

/-- Secret trapdoor key for string-rewriting bit encryption: a secret word homomorphism `hom` into
a finite length-reducing Church–Rosser rewriting system `secRules` respecting every public rule
and separating `word0` from `word1`. Setting `hom` to the identity homomorphism specializes to
Oleshchuk's Church–Rosser scheme ([Oleshchuk1995]; surveyed in [Niemi1997]); general `hom`
captures Wagner–Magyarik's homomorphic presentation disguise ([WagnerMagyarik1985]; surveyed in
[Niemi1997]). -/
structure ThueSecretKey (α β : Type) where
  /-- The associated public key. -/
  pubKey : ThuePublicKey α
  /-- Secret length-reducing Church–Rosser rewriting rules. -/
  secRules : List (Domino β)
  /-- Secret word homomorphism from the public alphabet to the secret alphabet. -/
  hom : Language.Hom α β
  /-- Every secret rule strictly decreases word length. -/
  lengthReducing : IsLengthReducing (· ∈ secRules)
  /-- The secret rewriting relation is Church–Rosser. -/
  churchRosser : ChurchRosser (Rewrites (· ∈ secRules))
  /-- Every public rule maps under `hom` to a pair congruent in `secRules`. -/
  rules_sound : ∀ d ∈ pubKey.pubRules, ThueCong (· ∈ secRules) (hom d.top) (hom d.bottom)
  /-- The two plaintext representatives remain inequivalent in the secret quotient. -/
  distinct : ¬ ThueCong (· ∈ secRules) (hom pubKey.word0) (hom pubKey.word1)

/-- The two plaintext representatives of a valid key are also publicly inequivalent. -/
theorem ThueSecretKey.not_thueCong_public {α β : Type} (sk : ThueSecretKey α β) :
    ¬ ThueCong (· ∈ sk.pubKey.pubRules) sk.pubKey.word0 sk.pubKey.word1 := fun h =>
  sk.distinct (thueCong_map_of_thueCong sk.hom sk.rules_sound h)

/-- Executable secret-key decryption: apply `sk.hom`, compute its normal form under `sk.secRules`,
and compare against the normal forms of `sk.hom word0` and `sk.hom word1`. -/
@[expose] def ThueSecretKey.decrypt {α β : Type} [DecidableEq β]
    (sk : ThueSecretKey α β) (c : List α) : Option Bool :=
  let nf := reduce sk.secRules sk.lengthReducing (sk.hom c)
  if nf = reduce sk.secRules sk.lengthReducing (sk.hom sk.pubKey.word0) then
    some false
  else if nf = reduce sk.secRules sk.lengthReducing (sk.hom sk.pubKey.word1) then
    some true
  else
    none

/-- Any ciphertext publicly Thue-congruent to `pk.bitWord b` decrypts uniquely to `some b`. -/
theorem ThueSecretKey.decrypt_of_thueCong {α β : Type} [DecidableEq β]
    (sk : ThueSecretKey α β) {b : Bool} {c : List α}
    (h : ThueCong (· ∈ sk.pubKey.pubRules) (sk.pubKey.bitWord b) c) :
    sk.decrypt c = some b := by
  have hsec : ThueCong (· ∈ sk.secRules) (sk.hom (sk.pubKey.bitWord b)) (sk.hom c) :=
    thueCong_map_of_thueCong sk.hom sk.rules_sound h
  have hnf := reduce_eq_of_thueCong sk.lengthReducing sk.churchRosser hsec
  have hneq :
      reduce sk.secRules sk.lengthReducing (sk.hom sk.pubKey.word1) ≠
        reduce sk.secRules sk.lengthReducing (sk.hom sk.pubKey.word0) := fun heq =>
    sk.distinct ((thueCong_iff_reduce_eq sk.lengthReducing sk.churchRosser).mpr heq.symm)
  unfold ThueSecretKey.decrypt
  cases b with
  | false =>
    simp only [ThuePublicKey.bitWord_false] at hnf
    simp [hnf.symm]
  | true =>
    simp only [ThuePublicKey.bitWord_true] at hnf
    simp [hnf.symm, hneq]

/-- One random bidirectional rewriting step from `rules` applied to `w`. If `rules` is empty, `w`
is returned unchanged; otherwise a rule and direction are drawn uniformly and applied at the
leftmost matching position (leaving `w` unchanged when the chosen rule does not match). -/
@[expose] def randomRewriteStep {α : Type} [DecidableEq α] (rules : List (Domino α)) (w : List α) :
    ProbComp (List α) :=
  match h : rules.length with
  | 0 => pure w
  | n + 1 => do
    let idx ← ProbComp.unifFin n
    let dir ← ProbComp.unifFin 1
    let d := rules.get (idx.cast h.symm)
    let rule := if dir.val = 0 then d else ⟨d.bottom, d.top⟩
    return (applyRule? rule w).getD w

/-- Every output of `randomRewriteStep rules w` lies in the Thue congruence class of `w`. -/
theorem thueCong_of_mem_support_randomRewriteStep {α : Type} [DecidableEq α]
    (rules : List (Domino α)) (w v : List α)
    (hv : v ∈ (ProbComp.eval (randomRewriteStep rules w)).support) :
    ThueCong (· ∈ rules) w v := by
  unfold randomRewriteStep at hv
  split at hv
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact EqvGen.refl _
  · rename_i n hlen
    supp_cases hv with ⟨idx, dir, rfl⟩
    set d := rules.get (idx.cast hlen.symm)
    have hd : d ∈ rules := List.get_mem rules _
    set rule : Domino α := if dir.val = 0 then d else ⟨d.bottom, d.top⟩
    cases hopt : applyRule? rule w with
    | none => exact EqvGen.refl w
    | some v' =>
      obtain ⟨p, s, hw, hv'⟩ := exists_split_of_applyRule?_eq_some rule hopt
      have hsym : SymmRules (· ∈ rules) rule := by
        dsimp only [rule]
        split_ifs
        · exact Or.inl hd
        · exact Or.inr hd
      have hstep : Rewrites (SymmRules (· ∈ rules)) w v' := ⟨p, rule, s, hsym, hw, hv'⟩
      simpa only [Option.getD_some] using
        reflTransGen_rewrites_symmRules_iff_thueCong.mp (ReflTransGen.single hstep)

/-- Apply `steps` consecutive random bidirectional rewriting steps from `rules` starting at `w`. -/
@[expose] def randomRewriteWalk {α : Type} [DecidableEq α] (rules : List (Domino α)) :
    ℕ → List α → ProbComp (List α)
  | 0, w => pure w
  | steps + 1, w => do
    let w' ← randomRewriteStep rules w
    randomRewriteWalk rules steps w'

/-- Every output of `randomRewriteWalk rules steps w` lies in the Thue congruence class of `w`. -/
theorem thueCong_of_mem_support_randomRewriteWalk {α : Type} [DecidableEq α]
    (rules : List (Domino α)) :
    ∀ (steps : ℕ) (w v : List α),
      v ∈ (ProbComp.eval (randomRewriteWalk rules steps w)).support →
      ThueCong (· ∈ rules) w v
  | 0, w, v, hv => by
    simp only [randomRewriteWalk, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    exact EqvGen.refl _
  | steps + 1, w, v, hv => by
    simp only [randomRewriteWalk, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hv
    obtain ⟨w', hw', hv'⟩ := hv
    exact (thueCong_of_mem_support_randomRewriteStep rules w w' hw').trans _ _ _
      (thueCong_of_mem_support_randomRewriteWalk rules steps w' v hv')

/-- Public-key bit-encryption scheme (`Cslib.Crypto.PKE`) built from a key generator over
`ThueSecretKey α β` and any public rewriting sampler `encWalk`. -/
@[expose] def thuePKE {α β : Type} [DecidableEq β]
    (keyGen : ProbComp (ThueSecretKey α β))
    (encWalk : ThuePublicKey α → List α → ProbComp (List α)) :
    PKE (ThuePublicKey α) (ThueSecretKey α β) Bool (List α) where
  keyGen := do
    let sk ← keyGen
    return (sk.pubKey, sk)
  encrypt pk b := encWalk pk (pk.bitWord b)
  decrypt sk c := sk.decrypt c

/-- `thuePKE` satisfies `PKE.Correct` whenever `encWalk` stays inside the public Thue congruence
class. -/
theorem thuePKE_correct {α β : Type} [DecidableEq β]
    (keyGen : ProbComp (ThueSecretKey α β))
    (encWalk : ThuePublicKey α → List α → ProbComp (List α))
    (hwalk : ∀ pk w c, c ∈ (ProbComp.eval (encWalk pk w)).support →
      ThueCong (· ∈ pk.pubRules) w c) :
    (thuePKE keyGen encWalk).Correct := by
  intro keys hkeys b c hc
  supp_cases hkeys [thuePKE] with ⟨sk, -, rfl⟩
  exact sk.decrypt_of_thueCong (hwalk sk.pubKey (sk.pubKey.bitWord b) c hc)

/-- Specialization of `thuePKE_correct` to the executable `steps`-step bidirectional walk
`randomRewriteWalk`. -/
theorem thuePKE_randomRewriteWalk_correct {α β : Type} [DecidableEq α] [DecidableEq β]
    (keyGen : ProbComp (ThueSecretKey α β)) (steps : ℕ) :
    (thuePKE keyGen (fun pk w => randomRewriteWalk pk.pubRules steps w)).Correct :=
  thuePKE_correct keyGen _ fun pk w c hc =>
    thueCong_of_mem_support_randomRewriteWalk pk.pubRules steps w c hc

/-- A `TwoStage` CPA adversary that requests the challenge pair `(false, true)` and runs a
word-choice decider `dec` on the challenge ciphertext. -/
@[expose] def wordChoiceAdversary {α : Type} (dec : ThuePublicKey α → List α → Bool) :
    TwoStage (ThuePublicKey α) (MessagePair Bool) (List α) Bool (ThuePublicKey α) where
  choose pk := pure (⟨false, true⟩, pk)
  guess pk c := pure (dec pk c)

/-- **Algebraic CPA barrier**: any deterministic decider `dec` for the public word-choice problem
(distinguishing the public Thue congruence classes of `word0` and `word1`) achieves CPA advantage
`1` against `thuePKE` in `PKE.cpaExperiment`. -/
theorem cpaAdvantage_thuePKE_eq_one_of_wordChoiceDecider {α β : Type} [DecidableEq β]
    (keyGen : ProbComp (ThueSecretKey α β))
    (encWalk : ThuePublicKey α → List α → ProbComp (List α))
    (hwalk : ∀ pk w c, c ∈ (ProbComp.eval (encWalk pk w)).support →
      ThueCong (· ∈ pk.pubRules) w c)
    (dec : ThuePublicKey α → List α → Bool)
    (hdec : ∀ sk ∈ (ProbComp.eval keyGen).support,
      (∀ c, ThueCong (· ∈ sk.pubKey.pubRules) sk.pubKey.word0 c → dec sk.pubKey c = false) ∧
      (∀ c, ThueCong (· ∈ sk.pubKey.pubRules) sk.pubKey.word1 c → dec sk.pubKey c = true)) :
    let E := thuePKE keyGen encWalk
    let A := wordChoiceAdversary dec
    Game.advantage
      (ProbComp.eval (E.cpaExperiment (fun _ _ _ => true) A false))
      (ProbComp.eval (E.cpaExperiment (fun _ _ _ => true) A true)) = 1 := by
  dsimp only
  refine Game.advantage_eq_one_of_support Bool.false_ne_true (fun _ hr => ?_) (fun _ hr => ?_)
  · supp_cases hr [PKE.cpaExperiment, thuePKE, wordChoiceAdversary, lrExperiment] with
      ⟨_, ⟨sk, hsk, rfl⟩, c, hc, rfl⟩
    exact (hdec sk hsk).1 c (hwalk sk.pubKey sk.pubKey.word0 c hc)
  · supp_cases hr [PKE.cpaExperiment, thuePKE, wordChoiceAdversary, lrExperiment] with
      ⟨_, ⟨sk, hsk, rfl⟩, c, hc, rfl⟩
    exact (hdec sk hsk).2 c (hwalk sk.pubKey sk.pubKey.word1 c hc)

/-- **Weak-key / completion attack**: if every key generated by `keyGen` has a length-reducing
Church–Rosser public rule list, then public normal-form reduction `reduce` (guarded by decidability
of `IsLengthReducing (· ∈ pk.pubRules)`) yields an explicit `TwoStage` adversary achieving CPA
advantage `1`. -/
theorem cpaAdvantage_thuePKE_eq_one_of_public_churchRosser {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (keyGen : ProbComp (ThueSecretKey α β))
    (encWalk : ThuePublicKey α → List α → ProbComp (List α))
    (hwalk : ∀ pk w c, c ∈ (ProbComp.eval (encWalk pk w)).support →
      ThueCong (· ∈ pk.pubRules) w c)
    (hpubLen : ∀ sk ∈ (ProbComp.eval keyGen).support, IsLengthReducing (· ∈ sk.pubKey.pubRules))
    (hpubCR : ∀ sk ∈ (ProbComp.eval keyGen).support,
      ChurchRosser (Rewrites (· ∈ sk.pubKey.pubRules))) :
    let dec : ThuePublicKey α → List α → Bool := fun pk c =>
      if h : IsLengthReducing (· ∈ pk.pubRules) then
        decide (reduce pk.pubRules h c = reduce pk.pubRules h pk.word1)
      else
        false
    let E := thuePKE keyGen encWalk
    Game.advantage
      (ProbComp.eval (E.cpaExperiment (fun _ _ _ => true) (wordChoiceAdversary dec) false))
      (ProbComp.eval (E.cpaExperiment (fun _ _ _ => true) (wordChoiceAdversary dec) true)) = 1 := by
  intro dec E
  refine cpaAdvantage_thuePKE_eq_one_of_wordChoiceDecider keyGen encWalk hwalk dec fun sk hsk => ?_
  have hlen : IsLengthReducing (· ∈ sk.pubKey.pubRules) := hpubLen sk hsk
  have hCR : ChurchRosser (Rewrites (· ∈ sk.pubKey.pubRules)) := hpubCR sk hsk
  constructor
  · intro c hcong
    have hred := reduce_eq_of_thueCong hlen hCR hcong
    dsimp only [dec]
    rw [dite_eq_left_of_eq_true (eq_true hlen), decide_eq_false_iff_not, ← hred]
    intro heq
    exact sk.not_thueCong_public ((thueCong_iff_reduce_eq hlen hCR).mpr heq)
  · intro c hcong
    have hred := reduce_eq_of_thueCong hlen hCR hcong
    dsimp only [dec]
    rw [dite_eq_left_of_eq_true (eq_true hlen), decide_eq_true_iff, hred]

end ThuePKE

/-! ### Iterated-morphism (DT0L) public-key encryption (Salomaa–Yu) -/

section MorphismPKE

/-- Public key for a DT0L iterated-morphism encryption scheme ([SalomaaYu1986]; [Kari1989];
surveyed in [Niemi1997]): a plaintext embedding `embed` into a working alphabet `α` together with a
family of public table endomorphisms `tables`. -/
structure MorphismPublicKey (α β ι : Type) where
  /-- Embedding of plaintext words over `β` into the working alphabet `α`. -/
  embed : Language.Hom β α
  /-- Public DT0L table endomorphisms on the working alphabet `α`. -/
  tables : ι → Language.Hom α α

/-- Secret key for DT0L iterated-morphism encryption: a projection morphism `proj : Hom α β` that
is left-inverse to `embed` and invariant under every public table morphism. -/
structure MorphismSecretKey (α β ι : Type) where
  /-- The associated public key. -/
  pubKey : MorphismPublicKey α β ι
  /-- Secret projection / erasing morphism recovering the plaintext word. -/
  proj : Language.Hom α β
  /-- `proj` recovers every embedded plaintext word. -/
  proj_embed : ∀ m, proj (pubKey.embed m) = m
  /-- Every public table morphism leaves `proj` invariant. -/
  proj_invariant : ∀ i w, proj (pubKey.tables i w) = proj w

/-- Public-key encryption scheme (`Cslib.Crypto.PKE`) using DT0L control-word iteration of public
morphisms and secret projection decryption. -/
@[expose] def morphismPKE {α β ι : Type}
    (keyGen : ProbComp (MorphismSecretKey α β ι))
    (sampleCtrl : MorphismPublicKey α β ι → ProbComp (List ι)) :
    PKE (MorphismPublicKey α β ι) (MorphismSecretKey α β ι) (List β) (List α) where
  keyGen := do
    let sk ← keyGen
    return (sk.pubKey, sk)
  encrypt pk m := do
    let ctrl ← sampleCtrl pk
    return Morphism.composeControl pk.tables ctrl (pk.embed m)
  decrypt sk c := some (sk.proj c)

/-- `morphismPKE` satisfies `PKE.Correct` for every control-word sampler `sampleCtrl`. -/
theorem morphismPKE_correct {α β ι : Type}
    (keyGen : ProbComp (MorphismSecretKey α β ι))
    (sampleCtrl : MorphismPublicKey α β ι → ProbComp (List ι)) :
    (morphismPKE keyGen sampleCtrl).Correct := by
  intro keys hkeys m c hc
  supp_cases hkeys [morphismPKE] with ⟨sk, -, rfl⟩
  supp_cases hc [morphismPKE] with ⟨ctrl, -, rfl⟩
  exact congrArg some
    (Morphism.apply_composeControl_of_leftInverse
      sk.proj_invariant sk.proj_embed ctrl m)

end MorphismPKE

/-! ### Prefix-free encodings and injective word morphisms -/

section PrefixFreeEncoding

/-- Every `Cslib.Crypto.PRF.IsPrefixFreeEncoding` lifts to an injective word homomorphism
`Language.Hom.lift`, bridging Frontier's PRF prefix-free encodings, Mathlib's
`InformationTheory.IsUniquelyDecodable`, and CSLib's `Language.Hom`. -/
theorem isPrefixFreeEncoding_injective_lift {α β : Type*} {c : α → List β}
    (h : PRF.IsPrefixFreeEncoding c) :
    Function.Injective (Language.Hom.lift c) :=
  Morphism.injective_lift_of_isPrefixFree h.injective h.ne_nil h.isPrefixFree_range

end PrefixFreeEncoding

/-! ### Concrete verified instances -/

section ConcreteInstances

/-- Concrete Wagner–Magyarik key over `Fin 4` disguised via a homomorphism into the non-commutative
free group on two generators (`freeGroupRules [0, 1]`). Its public rule list is provably **not**
Church–Rosser (`not_churchRosser_wagnerMagyarikExamplePubRules`), yet secret decryption is exact. -/
@[expose] def wagnerMagyarikExampleKey : ThueSecretKey (Fin 4) (Fin 2 ⊕ Fin 2) where
  pubKey :=
    { pubRules := [⟨[0, 1], []⟩, ⟨[1, 3], []⟩]
      word0 := [0]
      word1 := [2] }
  secRules := freeGroupRules [0, 1]
  hom := Language.Hom.lift fun i =>
    match i.val with
    | 0 => [Sum.inl 0]
    | 1 => [Sum.inr 0]
    | 2 => [Sum.inl 1]
    | _ => [Sum.inl 0]
  lengthReducing := isLengthReducing_freeGroupRules [0, 1]
  churchRosser := churchRosser_freeGroupRules [0, 1]
  rules_sound := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact EqvGen.rel _ _
        ⟨[], ⟨[Sum.inl 0, Sum.inr 0], []⟩, [], by simp [freeGroupRules], rfl, rfl⟩
    · exact EqvGen.rel _ _
        ⟨[], ⟨[Sum.inr 0, Sum.inl 0], []⟩, [], by simp [freeGroupRules], rfl, rfl⟩
  distinct := fun hcong => by
    have heq := ChurchRosser.normal_eq (churchRosser_freeGroupRules ([0, 1] : List (Fin 2)))
      (normal_singleton_freeGroupRules [0, 1] (Sum.inl 0))
      (normal_singleton_freeGroupRules [0, 1] (Sum.inl 1)) hcong
    exact absurd heq (by decide)

/-- The public rewriting system of `wagnerMagyarikExampleKey` is not Church–Rosser: `[0, 1, 3]`
reduces to two distinct publicly normal words `[3]` and `[0]`. -/
theorem not_churchRosser_wagnerMagyarikExamplePubRules :
    ¬ ChurchRosser (Rewrites (· ∈ wagnerMagyarikExampleKey.pubKey.pubRules)) := by
  intro hCR
  have h1 : Rewrites (· ∈ wagnerMagyarikExampleKey.pubKey.pubRules) [0, 1, 3] [3] :=
    ⟨[], ⟨[0, 1], []⟩, [3], by simp [wagnerMagyarikExampleKey], rfl, rfl⟩
  have h2 : Rewrites (· ∈ wagnerMagyarikExampleKey.pubKey.pubRules) [0, 1, 3] [0] :=
    ⟨[0], ⟨[1, 3], []⟩, [], by simp [wagnerMagyarikExampleKey], rfl, rfl⟩
  have hcong : ThueCong (· ∈ wagnerMagyarikExampleKey.pubKey.pubRules) [0] [3] :=
    (EqvGen.rel _ _ h2).symm.trans _ _ _ (EqvGen.rel _ _ h1)
  have hnorm0 : Normal (Rewrites (· ∈ wagnerMagyarikExampleKey.pubKey.pubRules)) [0] :=
    step?_eq_none_iff_normal.mp (by decide)
  have hnorm3 : Normal (Rewrites (· ∈ wagnerMagyarikExampleKey.pubKey.pubRules)) [3] :=
    step?_eq_none_iff_normal.mp (by decide)
  exact absurd (hCR.normal_eq hnorm0 hnorm3 hcong) (by decide)

/-- Concrete Oleshchuk key (`hom` = identity homomorphism) over the two-generator free group with a
derived public nested inverse-cancellation rule `[a, b, b⁻¹, a⁻¹] → ε` while hiding the elementary
cancellations in `secRules`. -/
@[expose] def oleshchukExampleKey : ThueSecretKey (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) where
  pubKey :=
    { pubRules := [⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], []⟩]
      word0 := [Sum.inl 0]
      word1 := [Sum.inl 1] }
  secRules := freeGroupRules [0, 1]
  hom := { toFun := id, map_nil' := rfl, map_append' := fun _ _ => rfl }
  lengthReducing := isLengthReducing_freeGroupRules [0, 1]
  churchRosser := churchRosser_freeGroupRules [0, 1]
  rules_sound := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    have hstep1 :
        Rewrites (· ∈ freeGroupRules ([0, 1] : List (Fin 2)))
          [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] [Sum.inl 0, Sum.inr 0] :=
      ⟨[Sum.inl 0], ⟨[Sum.inl 1, Sum.inr 1], []⟩, [Sum.inr 0],
        by simp [freeGroupRules], rfl, rfl⟩
    have hstep2 :
        Rewrites (· ∈ freeGroupRules ([0, 1] : List (Fin 2))) [Sum.inl 0, Sum.inr 0] [] :=
      ⟨[], ⟨[Sum.inl 0, Sum.inr 0], []⟩, [], by simp [freeGroupRules], rfl, rfl⟩
    exact (EqvGen.rel _ _ hstep1).trans _ _ _ (EqvGen.rel _ _ hstep2)
  distinct := fun hcong => by
    have heq := ChurchRosser.normal_eq (churchRosser_freeGroupRules ([0, 1] : List (Fin 2)))
      (normal_singleton_freeGroupRules [0, 1] (Sum.inl 0))
      (normal_singleton_freeGroupRules [0, 1] (Sum.inl 1)) hcong
    exact absurd heq (by decide)

/-- Concrete DT0L projection-invariant key over plaintext alphabet `Bool` with two noise symbols
`Fin 2` and two non-commuting expanding table morphisms `h₀, h₁`. -/
@[expose] def dt0lExampleKey : MorphismSecretKey (Bool ⊕ Fin 2) Bool (Fin 2) where
  pubKey :=
    { embed := Morphism.embedLeft
      tables := fun i =>
        if i.val = 0 then
          Language.Hom.lift (Sum.elim
            (fun b => [Sum.inr 0, Sum.inl b, Sum.inr 1])
            (fun j => if j.val = 0 then [Sum.inr 1, Sum.inr 0] else [Sum.inr 0]))
        else
          Language.Hom.lift (Sum.elim
            (fun b => [Sum.inr 1, Sum.inl b, Sum.inr 0])
            (fun j => if j.val = 0 then [Sum.inr 0, Sum.inr 1] else [Sum.inr 1, Sum.inr 1])) }
  proj := Morphism.eraseRight
  proj_embed := Morphism.eraseRight_embedLeft
  proj_invariant := by
    intro i w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons, Language.Hom.map_append,
        Language.Hom.map_cons (f := Morphism.eraseRight), ih]
      congr 1
      rcases x with b | j
      · rcases i with ⟨_ | _, hi⟩ <;> rfl
      · rcases i with ⟨_ | _, hi⟩ <;> rcases j with ⟨_ | _, hj⟩ <;> rfl

/-- The two public table morphisms of `dt0lExampleKey` do not commute. -/
theorem dt0lExampleKey_tables_noncomm :
    dt0lExampleKey.pubKey.tables 0 (dt0lExampleKey.pubKey.tables 1 [Sum.inl false]) ≠
      dt0lExampleKey.pubKey.tables 1 (dt0lExampleKey.pubKey.tables 0 [Sum.inl false]) := by
  decide

/-! ### Checked PKE correctness and weak-key CPA barrier witnesses -/

private example (steps : ℕ) :
    (thuePKE (pure wagnerMagyarikExampleKey)
      (fun pk w => randomRewriteWalk pk.pubRules steps w)).Correct :=
  thuePKE_randomRewriteWalk_correct (pure wagnerMagyarikExampleKey) steps

private example (steps : ℕ) :
    (thuePKE (pure oleshchukExampleKey)
      (fun pk w => randomRewriteWalk pk.pubRules steps w)).Correct :=
  thuePKE_randomRewriteWalk_correct (pure oleshchukExampleKey) steps

private example (steps : ℕ) :
    (morphismPKE (pure dt0lExampleKey)
      (fun _ => OracleComp.replicate steps (ProbComp.unifFin 1))).Correct :=
  morphismPKE_correct (pure dt0lExampleKey) _

private example (steps : ℕ) :
    let weakKey : ThueSecretKey (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) :=
      { pubKey :=
          { pubRules := freeGroupRules [0, 1]
            word0 := [Sum.inl 0]
            word1 := [Sum.inl 1] }
        secRules := freeGroupRules [0, 1]
        hom := { toFun := id, map_nil' := rfl, map_append' := fun _ _ => rfl }
        lengthReducing := isLengthReducing_freeGroupRules [0, 1]
        churchRosser := churchRosser_freeGroupRules [0, 1]
        rules_sound := fun d hd =>
          EqvGen.rel _ _ ⟨[], d, [], hd, (List.append_nil d.top).symm,
            (List.append_nil d.bottom).symm⟩
        distinct := oleshchukExampleKey.distinct }
    let dec : ThuePublicKey (Fin 2 ⊕ Fin 2) → List (Fin 2 ⊕ Fin 2) → Bool := fun pk c =>
      if h : IsLengthReducing (· ∈ pk.pubRules) then
        decide (reduce pk.pubRules h c = reduce pk.pubRules h pk.word1)
      else
        false
    let E := thuePKE (pure weakKey) (fun pk w => randomRewriteWalk pk.pubRules steps w)
    Game.advantage
      (ProbComp.eval (E.cpaExperiment (fun _ _ _ => true) (wordChoiceAdversary dec) false))
      (ProbComp.eval (E.cpaExperiment (fun _ _ _ => true) (wordChoiceAdversary dec) true)) = 1 := by
  intro weakKey dec E
  refine cpaAdvantage_thuePKE_eq_one_of_public_churchRosser (pure weakKey)
    (fun pk w => randomRewriteWalk pk.pubRules steps w)
    (fun pk w c hc => thueCong_of_mem_support_randomRewriteWalk pk.pubRules steps w c hc)
    (fun sk hsk => ?_) (fun sk hsk => ?_)
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsk
    subst hsk
    exact isLengthReducing_freeGroupRules [0, 1]
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsk
    subst hsk
    exact churchRosser_freeGroupRules [0, 1]

private example :
    let code : Bool → List Bool := fun b => if b then [true, false] else [false]
    Function.Injective (Language.Hom.lift code) ∧
      ∀ m : List Bool,
        Morphism.decodePrefix? code [false, true]
          (fun b _ => by cases b <;> decide) (Language.Hom.lift code m) = some m := by
  intro code
  have hpf : PRF.IsPrefixFreeEncoding code :=
    PRF.IsPrefixFreeEncoding.iff_forall_prefix.mpr
      ⟨fun b => by cases b <;> decide, fun b₁ b₂ h => by cases b₁ <;> cases b₂ <;> simp_all [code]⟩
  refine ⟨isPrefixFreeEncoding_injective_lift hpf, fun m => ?_⟩
  exact Morphism.decodePrefix?_lift _
    (fun a _ b _ h => (PRF.IsPrefixFreeEncoding.iff_forall_prefix.mp hpf).2 a b h)
    (fun b _ => by cases b <;> simp)

end ConcreteInstances

end Cslib.Crypto.LanguageTheoretic
