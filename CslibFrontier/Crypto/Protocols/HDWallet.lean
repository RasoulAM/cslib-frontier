/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Cslib.Probability.PMF
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Additive Hierarchical Deterministic Key Derivation

Additive hierarchical deterministic (HD) key derivation in the style of BIP-32 (background context:
Wuille, 2012; Gutoski and Stebila, FC 2015 — neither primary source consulted directly), over
both an abstract `ZMod q`-module `G` and a `PrimeOrderGroupFamily`:

1. **Algebraic core and mixed paths:** `ExtPrivKey q C`, `ExtPubKey G C`, and `TweakOut q C`, with
   single-step unhardened (`ckdPriv`, `ckdPub`), hardened (`ckdPrivHardened`), and mixed
   (`KeyHop`, `ckdPrivStep`, `List.foldlM`-based `derivePrivPath`, `derivePubPath`,
   `deriveMixedPath`) `Option`-returning derivation rejecting zero parent keys, zero tweaks, and
   zero derived child keys (`ne_zero_of_ckdPriv_eq_some`, `pk_ne_zero_of_ckdPub_eq_some`,
   `ne_zero_of_ckdPrivHardened_eq_some`, `ne_zero_of_derivePrivPath_eq_some`,
   `pk_ne_zero_of_derivePubPath_eq_some`), public-private homomorphism (`toExtPubKey_ckdPriv`,
   `toExtPubKey_derivePrivPath`), and nonzero unhardened extended-key recovery
   (`recoverParentXprv`, `recoverRootXprv`, `recoverParentXprv_zero`, `recoverRootXprv_zero`,
   `recoverSuffixXprv_deriveMixedPath`).
2. **Query-model hardened unpredictability:** In the finite random-oracle model (`ProbOracleComp`),
   given the full extended public key `toExtPubKey g xprv` (including `xprv.chainCode`) — and even
   a leaked sibling hardened child `ckdPrivHardened H xprv i` — any adversary predicting a valid
   public key `(toExtPubKey g ch).pk` of a distinct hardened child `ckdPrivHardened H xprv j =
   some ch` succeeds with probability at most the oracle-hit probability on
   `⟨xprv.sk, xprv.chainCode, j⟩` plus `1 / q`
   (`succProbability_hardenedPredict_le_hit`, `succProbability_hardenedSiblingPredict_le_hit`).
3. **PRF-based multi-child unhardened unlinkability:** Over a `PrimeOrderGroupFamily`, sampling a
   nonzero master key via `PrimeOrderGroupFamily.sampleNonzeroExp`, keeping the root chain code
   `cc` secret, and deriving valid unhardened children via `ckdPub` with a
   `PseudorandomFunctionOver` (`hdPRFTweak`) excludes zero master keys, zero child keys, and
   parent-colliding child keys (`mem_support_hdRealChildren`, `mem_support_hdIdealChildren`) and
   yields a distribution computationally indistinguishable from the ideal filtered multi-child
   ensemble (`advantage_hdMultiChild_le`, `hdRealChildren_indistinguishable`).

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.ExtPrivKey`, `Cslib.Crypto.Protocols.HDWallet.ExtPubKey`,
  `Cslib.Crypto.Protocols.HDWallet.TweakOut`, `Cslib.Crypto.Protocols.HDWallet.KeyHop`: key pairs,
  tweak outputs, and normal/hardened path hops.
* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey`, `Cslib.Crypto.Protocols.HDWallet.ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.ckdPub`, `Cslib.Crypto.Protocols.HDWallet.ckdPrivHardened`,
  `Cslib.Crypto.Protocols.HDWallet.ckdPrivStep`: key projection and checked single-step
  derivations.
* `Cslib.Crypto.Protocols.HDWallet.derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.derivePubPath`,
  `Cslib.Crypto.Protocols.HDWallet.deriveMixedPath`: `List.foldlM` path derivations.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentXprv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootXprv`: nonzero unhardened parent and root
  extended-key recovery.
* `Cslib.Crypto.Protocols.HDWallet.HardQuery`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedPredictGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedPredictHitGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedSiblingPredictGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedSiblingPredictHitGame`: query-model hardened
  unpredictability and hit-event games.
* `Cslib.Crypto.Protocols.HDWallet.HDChildWord`, `Cslib.Crypto.Protocols.HDWallet.encHDChildWord`,
  `Cslib.Crypto.Protocols.HDWallet.HDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.encHDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.hdPRFInput`, `Cslib.Crypto.Protocols.HDWallet.hdPRFTweak`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.hdIdealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.hdToPRFDistinguisher`: PRF-backed unhardened multi-child
  derivation ensembles and reduction.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.ne_zero_of_ckdPriv_eq_some`,
  `Cslib.Crypto.Protocols.HDWallet.pk_ne_zero_of_ckdPub_eq_some`,
  `Cslib.Crypto.Protocols.HDWallet.ne_zero_of_ckdPrivHardened_eq_some`,
  `Cslib.Crypto.Protocols.HDWallet.ne_zero_of_derivePrivPath_eq_some`,
  `Cslib.Crypto.Protocols.HDWallet.pk_ne_zero_of_derivePubPath_eq_some`: nonvanishing parent, tweak,
  and derived-key invariants.
* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.deriveMixedPath_append`: algebraic commutation and mixed-path
  composition.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentXprv_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootXprv_derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.recoverSuffixXprv_deriveMixedPath`: unhardened parent, root,
  and mixed-path unhardened-suffix key recovery.
* `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_le_hit`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedSiblingPredict_le_hit`: ROM bounds for
  hardened child public-key prediction.
* `Cslib.Crypto.Protocols.HDWallet.mem_support_hdRealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.mem_support_hdIdealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.isOraclePPT_hdToPRFDistinguisher`,
  `Cslib.Crypto.Protocols.HDWallet.isQueryBounded_hdToPRFDistinguisher`,
  `Cslib.Crypto.Protocols.HDWallet.exists_hdToPRFPrefix_isOraclePPTOn`,
  `Cslib.Crypto.Protocols.HDWallet.advantage_hdMultiChild_le`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren_indistinguishable`: support nondegeneracy,
  reduction efficiency, exact query bound, prefix factorization, and concrete/asymptotic
  multi-child unhardened unlinkability under `PseudorandomFunctionOver`.

## Scope

This module models algebraic HD derivation, ROM query-model bounds for `ckdPrivHardened` (treating
the oracle-hit bound abstractly; an explicit `PrimeOrderGroupFamily.DiscreteLog` reduction is out of
scope here), and computational multi-child unlinkability when the parent chain code is kept secret
under a `PseudorandomFunctionOver`. Concrete HMAC-SHA512 instantiation, ECDSA/Schnorr related-key
signatures, byte serialization, and primary-source BIP-32/Gutoski–Stebila locators are not
formalized or claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 3.11 (p. 84), Attack Game 4.2 and Definition 4.2 (Section 4.4, pp. 132–133), and
  Definition 10.9 (Section 10.5.2, p. 413).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986]
  (pseudorandom function background).
-/

public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable {q : ℕ} {G C Idx : Type*}

/-! ### Extended Keys, Single-Step Derivation, and Paths -/

section Algebraic

/-- Extended private key pairing a scalar in `ZMod q` with a chain code. -/
@[ext] structure ExtPrivKey (q : ℕ) (C : Type*) where
  /-- Secret scalar modulo `q`. -/
  sk : ZMod q
  /-- Chain code used to domain-separate child tweaks. -/
  chainCode : C

/-- Handwritten decidable equality on `ExtPrivKey` so `decide` reduces across `module`
boundaries. -/
instance instDecidableEqExtPrivKey {q : ℕ} {C : Type*} [DecidableEq C] :
    DecidableEq (ExtPrivKey q C) :=
  fun a b =>
    if hsk : a.sk = b.sk then
      if hcc : a.chainCode = b.chainCode then isTrue (ExtPrivKey.ext hsk hcc)
      else isFalse fun h => hcc (congrArg ExtPrivKey.chainCode h)
    else isFalse fun h => hsk (congrArg ExtPrivKey.sk h)

/-- Extended public key pairing a group element in `G` with a chain code. -/
@[ext] structure ExtPubKey (G C : Type*) where
  /-- Public group element `sk • g`. -/
  pk : G
  /-- Chain code forwarded from the corresponding extended private key. -/
  chainCode : C

/-- Handwritten decidable equality on `ExtPubKey` so `decide` reduces across `module`
boundaries. -/
instance instDecidableEqExtPubKey {G C : Type*} [DecidableEq G] [DecidableEq C] :
    DecidableEq (ExtPubKey G C) :=
  fun a b =>
    if hpk : a.pk = b.pk then
      if hcc : a.chainCode = b.chainCode then isTrue (ExtPubKey.ext hpk hcc)
      else isFalse fun h => hcc (congrArg ExtPubKey.chainCode h)
    else isFalse fun h => hpk (congrArg ExtPubKey.pk h)

/-- Output of a child tweak oracle: scalar offset `delta` and child chain code. -/
structure TweakOut (q : ℕ) (C : Type*) where
  /-- Additive scalar tweak modulo `q`. -/
  delta : ZMod q
  /-- Derived child chain code. -/
  chainCode : C
  deriving DecidableEq

/-- Derivation hop along a hierarchical path: either unhardened (`normal`) or `hardened`. -/
inductive KeyHop (Idx : Type*) where
  /-- Unhardened hop deriving from public `(pk, chainCode, idx)`. -/
  | normal (idx : Idx)
  /-- Hardened hop deriving from secret `(sk, chainCode, idx)`. -/
  | hardened (idx : Idx)
  deriving DecidableEq

/-- Project an extended private key to its extended public key with respect to generator `g`. -/
@[expose] def toExtPubKey [SMul (ZMod q) G] (g : G) (xprv : ExtPrivKey q C) : ExtPubKey G C :=
  ⟨xprv.sk • g, xprv.chainCode⟩

/-- Single-step unhardened private child key derivation from `(xprv.sk • g, xprv.chainCode, idx)`,
returning `none` when the parent scalar vanishes (`xprv.sk = 0`), the tweak vanishes
(`out.delta = 0`), or the derived child scalar vanishes (`xprv.sk + out.delta = 0`). -/
@[expose] def ckdPriv [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : Option (ExtPrivKey q C) :=
  let out := H (xprv.sk • g) xprv.chainCode idx
  let sk' := xprv.sk + out.delta
  if xprv.sk == 0 || out.delta == 0 || sk' == 0 then none
  else some ⟨sk', out.chainCode⟩

/-- Single-step unhardened public child key derivation from `(xpub.pk, xpub.chainCode, idx)`,
returning `none` when the parent public key is the identity (`xpub.pk = 0`), the tweak vanishes
(`out.delta = 0`), or the derived child public key is the identity (`xpub.pk + out.delta • g = 0`).
-/
@[expose] def ckdPub [Zero G] [Add G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) : Option (ExtPubKey G C) :=
  let out := H xpub.pk xpub.chainCode idx
  let pk' := xpub.pk + out.delta • g
  if xpub.pk == 0 || out.delta == 0 || pk' == 0 then none
  else some ⟨pk', out.chainCode⟩

/-- Single-step hardened private child derivation keyed by `(xprv.sk, xprv.chainCode, idx)`,
returning `none` when the parent scalar vanishes (`xprv.sk = 0`), the tweak vanishes
(`out.delta = 0`), or the derived child scalar vanishes (`xprv.sk + out.delta = 0`). -/
@[expose] def ckdPrivHardened (H : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : Option (ExtPrivKey q C) :=
  let out := H xprv.sk xprv.chainCode idx
  let sk' := xprv.sk + out.delta
  if xprv.sk == 0 || out.delta == 0 || sk' == 0 then none
  else some ⟨sk', out.chainCode⟩

/-- Single private-key derivation step along either a `normal` or `hardened` hop. -/
@[expose] def ckdPrivStep [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) : KeyHop Idx → Option (ExtPrivKey q C)
  | .normal idx => ckdPriv g pubH xprv idx
  | .hardened idx => ckdPrivHardened hardH xprv idx

/-- Multi-step unhardened private key derivation along `path` via `List.foldlM`, rejecting a zero
root scalar `xprv.sk = 0`. -/
@[expose] def derivePrivPath [SMul (ZMod q) G] (g : G)
    (H : G → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (path : List Idx) :
    Option (ExtPrivKey q C) :=
  if xprv.sk == 0 then none else path.foldlM (ckdPriv g H) xprv

/-- Multi-step unhardened public key derivation along `path` via `List.foldlM`, rejecting an
identity root public key `xpub.pk = 0`. -/
@[expose] def derivePubPath [Zero G] [Add G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) : Option (ExtPubKey G C) :=
  if xpub.pk == 0 then none else path.foldlM (ckdPub g H) xpub

/-- Multi-step mixed private key derivation along `path` via `List.foldlM`, rejecting a zero root
scalar `xprv.sk = 0`. -/
@[expose] def deriveMixedPath [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List (KeyHop Idx)) : Option (ExtPrivKey q C) :=
  if xprv.sk == 0 then none else path.foldlM (ckdPrivStep g pubH hardH) xprv

/-- Every successful unhardened private child derivation has nonzero parent scalar, nonzero tweak,
and nonzero derived child scalar. -/
theorem ne_zero_of_ckdPriv_eq_some [SMul (ZMod q) G] {g : G} {H : G → C → Idx → TweakOut q C}
    {xprv child : ExtPrivKey q C} {idx : Idx} (h : ckdPriv g H xprv idx = some child) :
    xprv.sk ≠ 0 ∧ (H (xprv.sk • g) xprv.chainCode idx).delta ≠ 0 ∧ child.sk ≠ 0 ∧
      child = ⟨xprv.sk + (H (xprv.sk • g) xprv.chainCode idx).delta,
        (H (xprv.sk • g) xprv.chainCode idx).chainCode⟩ := by
  dsimp only [ckdPriv] at h
  split_ifs at h with hbad
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
  obtain rfl : _ = child := Option.some.inj h
  exact ⟨hbad.1.1, hbad.1.2, hbad.2, rfl⟩

/-- Every successful unhardened public child derivation has non-identity parent public key, nonzero
tweak, and non-identity derived child public key. -/
theorem pk_ne_zero_of_ckdPub_eq_some [Zero G] [Add G] [SMul (ZMod q) G] [DecidableEq G]
    {g : G} {H : G → C → Idx → TweakOut q C} {xpub child : ExtPubKey G C} {idx : Idx}
    (h : ckdPub g H xpub idx = some child) :
    xpub.pk ≠ 0 ∧ (H xpub.pk xpub.chainCode idx).delta ≠ 0 ∧ child.pk ≠ 0 ∧
      child = ⟨xpub.pk + (H xpub.pk xpub.chainCode idx).delta • g,
        (H xpub.pk xpub.chainCode idx).chainCode⟩ := by
  dsimp only [ckdPub] at h
  split_ifs at h with hbad
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
  obtain rfl : _ = child := Option.some.inj h
  exact ⟨hbad.1.1, hbad.1.2, hbad.2, rfl⟩

/-- Every successful hardened child derivation has nonzero parent scalar, nonzero tweak, and
nonzero derived child scalar. -/
theorem ne_zero_of_ckdPrivHardened_eq_some {H : ZMod q → C → Idx → TweakOut q C}
    {xprv child : ExtPrivKey q C} {idx : Idx} (h : ckdPrivHardened H xprv idx = some child) :
    xprv.sk ≠ 0 ∧ (H xprv.sk xprv.chainCode idx).delta ≠ 0 ∧ child.sk ≠ 0 ∧
      child = ⟨xprv.sk + (H xprv.sk xprv.chainCode idx).delta,
        (H xprv.sk xprv.chainCode idx).chainCode⟩ := by
  dsimp only [ckdPrivHardened] at h
  split_ifs at h with hbad
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
  obtain rfl : _ = child := Option.some.inj h
  exact ⟨hbad.1.1, hbad.1.2, hbad.2, rfl⟩

private theorem ne_zero_of_ckdPrivStep_eq_some [SMul (ZMod q) G] {g : G}
    {pubH : G → C → Idx → TweakOut q C} {hardH : ZMod q → C → Idx → TweakOut q C}
    {xprv child : ExtPrivKey q C} {hop : KeyHop Idx}
    (h : ckdPrivStep g pubH hardH xprv hop = some child) : child.sk ≠ 0 := by
  cases hop with
  | normal idx => exact (ne_zero_of_ckdPriv_eq_some h).2.2.1
  | hardened idx => exact (ne_zero_of_ckdPrivHardened_eq_some h).2.2.1

private theorem foldlM_ne_zero {α β : Type*} (P : α → Prop) {f : α → β → Option α}
    (hf : ∀ {a a' b}, f a b = some a' → P a') :
    ∀ {l : List β} {a a' : α}, P a → l.foldlM f a = some a' → P a'
  | [], _, _, ha, h => Option.some.inj h ▸ ha
  | b :: rest, a, _, _, h => by
    rw [List.foldlM_cons] at h
    cases hstep : f a b with
    | none => simp [hstep] at h
    | some mid =>
      simp only [hstep, Option.bind_eq_bind, Option.bind_some] at h
      exact foldlM_ne_zero P hf (hf hstep) h

/-- Every successful unhardened private path derivation has nonzero root and leaf scalars. -/
theorem ne_zero_of_derivePrivPath_eq_some [SMul (ZMod q) G] {g : G}
    {H : G → C → Idx → TweakOut q C} {xprv leaf : ExtPrivKey q C} {path : List Idx}
    (h : derivePrivPath g H xprv path = some leaf) : xprv.sk ≠ 0 ∧ leaf.sk ≠ 0 := by
  dsimp only [derivePrivPath] at h
  split_ifs at h with h0
  have hsk : xprv.sk ≠ 0 := by simpa only [beq_iff_eq] using h0
  exact ⟨hsk, foldlM_ne_zero (fun k => k.sk ≠ 0)
    (fun hstep => (ne_zero_of_ckdPriv_eq_some hstep).2.2.1) hsk h⟩

/-- Every successful unhardened public path derivation has non-identity root and leaf public keys.
-/
theorem pk_ne_zero_of_derivePubPath_eq_some [Zero G] [Add G] [SMul (ZMod q) G] [DecidableEq G]
    {g : G} {H : G → C → Idx → TweakOut q C} {xpub leaf : ExtPubKey G C} {path : List Idx}
    (h : derivePubPath g H xpub path = some leaf) : xpub.pk ≠ 0 ∧ leaf.pk ≠ 0 := by
  dsimp only [derivePubPath] at h
  split_ifs at h with h0
  have hpk : xpub.pk ≠ 0 := by simpa only [beq_iff_eq] using h0
  exact ⟨hpk, foldlM_ne_zero (fun k => k.pk ≠ 0)
    (fun hstep => match pk_ne_zero_of_ckdPub_eq_some hstep with | ⟨_, _, hch, _⟩ => hch) hpk h⟩

/-- Mixed path derivation restricted to `.normal` hops agrees with `derivePrivPath`. -/
theorem deriveMixedPath_map_normal [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    deriveMixedPath g pubH hardH xprv (path.map KeyHop.normal) =
      derivePrivPath g pubH xprv path := by
  have hfold : ∀ (l : List Idx) (k : ExtPrivKey q C),
      (l.map KeyHop.normal).foldlM (ckdPrivStep g pubH hardH) k =
        l.foldlM (ckdPriv g pubH) k := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons idx rest ih =>
      intro k
      simp only [List.map_cons, List.foldlM_cons, ckdPrivStep]
      cases ckdPriv g pubH k idx with
      | none => rfl
      | some child => exact ih child
  dsimp only [deriveMixedPath, derivePrivPath]
  split_ifs
  · rfl
  · exact hfold path xprv

/-- Mixed path derivation composes across concatenated hop lists via `Option.bind`. -/
theorem deriveMixedPath_append [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (p₁ p₂ : List (KeyHop Idx)) :
    deriveMixedPath g pubH hardH xprv (p₁ ++ p₂) =
      (deriveMixedPath g pubH hardH xprv p₁).bind (deriveMixedPath g pubH hardH · p₂) := by
  dsimp only [deriveMixedPath]
  split_ifs with h0
  · rfl
  · have hsk : xprv.sk ≠ 0 := by simpa only [beq_iff_eq] using h0
    rw [List.foldlM_append]
    cases hp₁ : p₁.foldlM (ckdPrivStep g pubH hardH) xprv with
    | none => rfl
    | some mid =>
      have hmid : mid.sk ≠ 0 :=
        foldlM_ne_zero (fun k => k.sk ≠ 0) ne_zero_of_ckdPrivStep_eq_some hsk hp₁
      simp [hmid]

/-- Recover the parent extended private key from the parent extended public key and one leaked
nonzero unhardened child private scalar `childSk` at index `idx`, returning `none` if the tweak,
child scalar, or recovered parent scalar vanishes. -/
@[expose] def recoverParentXprv (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) (childSk : ZMod q) : Option (ExtPrivKey q C) :=
  let out := H xpub.pk xpub.chainCode idx
  let parentSk := childSk - out.delta
  if out.delta == 0 || childSk == 0 || parentSk == 0 then none
  else some ⟨parentSk, xpub.chainCode⟩

/-- Recovering a parent extended private key from a zero child scalar always returns `none`. -/
@[simp] theorem recoverParentXprv_zero (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) :
    recoverParentXprv H xpub idx 0 = none := by
  simp [recoverParentXprv]

/-- Recover the root extended private key from the root extended public key, the unhardened
derivation path, and the leaked nonzero leaf private scalar, returning `none` if any hop aborts or
if `xpub.pk = 0` or `leafSk = 0`. -/
@[expose] def recoverRootXprv [Zero G] [Add G] [SMul (ZMod q) G] [DecidableEq G] (g : G)
    (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) (leafSk : ZMod q) : Option (ExtPrivKey q C) :=
  if xpub.pk == 0 || leafSk == 0 then none
  else
    match path with
    | [] => some ⟨leafSk, xpub.chainCode⟩
    | idx :: rest =>
      match ckdPub g H xpub idx with
      | none => none
      | some childPub =>
        match recoverRootXprv g H childPub rest leafSk with
        | none => none
        | some childPrv => recoverParentXprv H xpub idx childPrv.sk

/-- Recovering a root extended private key from a zero leaf scalar always returns `none`. -/
@[simp] theorem recoverRootXprv_zero [Zero G] [Add G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (H : G → C → Idx → TweakOut q C) (xpub : ExtPubKey G C) (path : List Idx) :
    recoverRootXprv g H xpub path 0 = none := by
  cases path <;> simp [recoverRootXprv]

/-- Leaking any valid unhardened child scalar (`ckdPriv g H xprv idx = some child`) together with
`toExtPubKey g xprv` recovers `some xprv`. -/
theorem recoverParentXprv_ckdPriv [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) {child : ExtPrivKey q C}
    (hckd : ckdPriv g H xprv idx = some child) :
    recoverParentXprv H (toExtPubKey g xprv) idx child.sk = some xprv := by
  obtain ⟨hsk, hdelta, hch, rfl⟩ := ne_zero_of_ckdPriv_eq_some hckd
  simp [recoverParentXprv, toExtPubKey, add_sub_cancel_right, hdelta, hch, hsk]

section ModuleOps

variable [AddCommMonoid G] [Module (ZMod q) G] [DecidableEq G]

omit [DecidableEq G] in
private theorem smul_eq_zero_iff_of_injective {g : G}
    (hg : Function.Injective fun s : ZMod q => s • g) (s : ZMod q) :
    s • g = 0 ↔ s = 0 :=
  ⟨fun h => hg (by simpa only [zero_smul] using h), fun h => by simp [h]⟩

/-- When `s ↦ s • g` is injective, unhardened private and public child derivation commute with
`toExtPubKey`. -/
theorem toExtPubKey_ckdPriv {g : G} (hg : Function.Injective fun s : ZMod q => s • g)
    (H : G → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (idx : Idx) :
    (ckdPriv g H xprv idx).map (toExtPubKey g) = ckdPub g H (toExtPubKey g xprv) idx := by
  have h0 : (xprv.sk • g == 0) = (xprv.sk == 0) :=
    Bool.eq_iff_iff.mpr (by simp [smul_eq_zero_iff_of_injective hg])
  have h1 :
      ((xprv.sk • g + (H (xprv.sk • g) xprv.chainCode idx).delta • g) == 0) =
        ((xprv.sk + (H (xprv.sk • g) xprv.chainCode idx).delta) == 0) := by
    rw [← add_smul]
    exact Bool.eq_iff_iff.mpr (by simp [smul_eq_zero_iff_of_injective hg])
  dsimp only [ckdPriv, ckdPub, toExtPubKey]
  rw [h0, h1]
  split_ifs
  · rfl
  · simp [toExtPubKey, add_smul]

/-- When `s ↦ s • g` is injective, multi-step unhardened private and public path derivation commute
with `toExtPubKey`. -/
theorem toExtPubKey_derivePrivPath {g : G} (hg : Function.Injective fun s : ZMod q => s • g)
    (H : G → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (path : List Idx) :
    (derivePrivPath g H xprv path).map (toExtPubKey g) =
      derivePubPath g H (toExtPubKey g xprv) path := by
  have hfold : ∀ (l : List Idx) (k : ExtPrivKey q C),
      (l.foldlM (ckdPriv g H) k).map (toExtPubKey g) =
        l.foldlM (ckdPub g H) (toExtPubKey g k) := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons idx rest ih =>
      intro k
      simp only [List.foldlM_cons]
      have hstep := toExtPubKey_ckdPriv hg H k idx
      cases hckd : ckdPriv g H k idx with
      | none =>
        rw [← hstep, hckd]
        rfl
      | some child =>
        rw [← hstep, hckd]
        exact ih child
  have h0 : ((toExtPubKey g xprv).pk == 0) = (xprv.sk == 0) :=
    Bool.eq_iff_iff.mpr (by simp [toExtPubKey, smul_eq_zero_iff_of_injective hg])
  dsimp only [derivePrivPath, derivePubPath]
  rw [h0]
  split_ifs
  · rfl
  · exact hfold path xprv

/-- When `s ↦ s • g` is injective, leaking any valid unhardened descendant scalar along `path`
together with the root extended public key recovers `some xprv`. -/
theorem recoverRootXprv_derivePrivPath {g : G} (hg : Function.Injective fun s : ZMod q => s • g)
    (H : G → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (path : List Idx)
    {leaf : ExtPrivKey q C} (hder : derivePrivPath g H xprv path = some leaf) :
    recoverRootXprv g H (toExtPubKey g xprv) path leaf.sk = some xprv := by
  induction path generalizing xprv with
  | nil =>
    obtain ⟨hsk, _⟩ := ne_zero_of_derivePrivPath_eq_some hder
    have hpk : xprv.sk • g ≠ 0 := mt (smul_eq_zero_iff_of_injective hg xprv.sk).mp hsk
    simp only [derivePrivPath, beq_eq_false_iff_ne.mpr hsk, Bool.false_eq_true, ↓reduceIte,
      List.foldlM_nil, pure] at hder
    obtain rfl := Option.some.inj hder
    simp [recoverRootXprv, toExtPubKey, hpk, hsk]
  | cons idx rest ih =>
    obtain ⟨hsk, hleaf⟩ := ne_zero_of_derivePrivPath_eq_some hder
    have hpk : xprv.sk • g ≠ 0 := mt (smul_eq_zero_iff_of_injective hg xprv.sk).mp hsk
    simp only [derivePrivPath, beq_eq_false_iff_ne.mpr hsk, Bool.false_eq_true, ↓reduceIte,
      List.foldlM_cons] at hder
    cases hckd : ckdPriv g H xprv idx with
    | none => simp [hckd] at hder
    | some child =>
      simp only [hckd, Option.bind_eq_bind, Option.bind_some] at hder
      obtain ⟨_, _, hch, _⟩ := ne_zero_of_ckdPriv_eq_some hckd
      have hderChild : derivePrivPath g H child rest = some leaf := by
        simp [derivePrivPath, hch, hder]
      have hpub : ckdPub g H (toExtPubKey g xprv) idx = some (toExtPubKey g child) := by
        rw [← toExtPubKey_ckdPriv hg H xprv idx, hckd]
        rfl
      have hrec := ih child hderChild
      have hpar := recoverParentXprv_ckdPriv g H xprv idx hckd
      rw [recoverRootXprv]
      have hcond : ((toExtPubKey g xprv).pk == 0 || leaf.sk == 0) = false := by
        simp [toExtPubKey, hpk, hleaf]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hpub, hrec, hpar]

/-- Along any valid mixed path `prefixHops ++ suffixNorms.map KeyHop.normal` (when `s ↦ s • g` is
injective), unhardened recovery from the intermediate extended public key `toExtPubKey g midXprv`
after `prefixHops` and the leaf scalar recovers `some midXprv`. -/
theorem recoverSuffixXprv_deriveMixedPath {g : G}
    (hg : Function.Injective fun s : ZMod q => s • g)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (rootXprv : ExtPrivKey q C) (prefixHops : List (KeyHop Idx)) (suffixNorms : List Idx)
    {leaf : ExtPrivKey q C}
    (hder : deriveMixedPath g pubH hardH rootXprv (prefixHops ++ suffixNorms.map KeyHop.normal) =
      some leaf) :
    ∃ midXprv, deriveMixedPath g pubH hardH rootXprv prefixHops = some midXprv ∧
      recoverRootXprv g pubH (toExtPubKey g midXprv) suffixNorms leaf.sk = some midXprv := by
  rw [deriveMixedPath_append, Option.bind_eq_some_iff] at hder
  obtain ⟨midXprv, hmid, hsuf⟩ := hder
  rw [deriveMixedPath_map_normal] at hsuf
  exact ⟨midXprv, hmid, recoverRootXprv_derivePrivPath hg pubH midXprv suffixNorms hsuf⟩

end ModuleOps

end Algebraic

/-! ### Query-Model Hardened Child-Key Unpredictability -/

section HardenedROM

/-- Query input for the hardened tweak random oracle. -/
structure HardQuery (q : ℕ) (C Idx : Type*) where
  /-- Parent secret scalar modulo `q`. -/
  sk : ZMod q
  /-- Parent chain code. -/
  chainCode : C
  /-- Hardened child index. -/
  idx : Idx
  deriving DecidableEq

instance (q : ℕ) [NeZero q] (C Idx : Type*) [Fintype C] [Fintype Idx] :
    Fintype (HardQuery q C Idx) :=
  Fintype.ofEquiv (ZMod q × C × Idx)
    { toFun := fun (sk, cc, idx) => ⟨sk, cc, idx⟩
      invFun := fun r => (r.sk, r.chainCode, r.idx)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private def tweakEquiv (q : ℕ) (C : Type*) : TweakOut q C ≃ ZMod q × C where
  toFun v := (v.delta, v.chainCode)
  invFun := fun (d, c) => ⟨d, c⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun (_, _) => rfl

instance (q : ℕ) [NeZero q] (C : Type*) [Fintype C] : Fintype (TweakOut q C) :=
  Fintype.ofEquiv (ZMod q × C)
    { toFun := fun (d, c) => ⟨d, c⟩
      invFun := fun v => (v.delta, v.chainCode)
      left_inv := fun (_, _) => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance (q : ℕ) (C : Type*) [Nonempty C] : Nonempty (TweakOut q C) :=
  ⟨⟨0, Classical.arbitrary C⟩⟩

section
variable {q : ℕ} {G C Idx : Type} [NeZero q] [SMul (ZMod q) G] [Fintype C] [Nonempty C]

private theorem tweak_guess_prob_le (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (sk : ZMod q) (guess : G) :
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).map fun v =>
      decide (!(sk == 0 || v.delta == 0 || (sk + v.delta) == 0) ∧
        guess = (sk + v.delta) • g)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  classical
  have hdelta : (PMF.uniformOfFintype (TweakOut q C)).map TweakOut.delta =
      PMF.uniformOfFintype (ZMod q) := by
    rw [← PMF.uniformOfFintype_prod_map_fst (α := ZMod q) (β := C)]
    relabel_uniform (tweakEquiv q C)
  have hmap : ((PMF.uniformOfFintype (TweakOut q C)).map fun v =>
        decide (!(sk == 0 || v.delta == 0 || (sk + v.delta) == 0) ∧
          guess = (sk + v.delta) • g)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun d =>
        PMF.pure (decide (!(sk == 0 || d == 0 || (sk + d) == 0) ∧ guess = (sk + d) • g)) := by
    rw [← hdelta, PMF.bind_map]
    rfl
  rw [hmap]
  simpa only [ZMod.card] using PMF.uniformOfFintype_bind_pure_apply_true_le fun a ha b hb =>
    add_left_cancel (hg ((of_decide_eq_true ha).2.symm.trans (of_decide_eq_true hb).2))

private theorem runLog_update_le_hit_add (H₀ : HardQuery q C Idx → TweakOut q C)
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g) (xprv : ExtPrivKey q C) (i : Idx)
    (M : ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    let q₀ : HardQuery q C Idx := ⟨xprv.sk, xprv.chainCode, i⟩
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
      (ProbComp.eval (M.runLog fun r => pure (Function.update H₀ q₀ v r))).bind fun z =>
        PMF.pure (decide (!(xprv.sk == 0 || v.delta == 0 || (xprv.sk + v.delta) == 0) ∧
          z.fst = (xprv.sk + v.delta) • g))) true ≤
      ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        (ProbComp.eval (M.runLog fun r => pure (Function.update H₀ q₀ v r))).bind fun z =>
          PMF.pure (decide (q₀ ∈ z.snd.map Prod.fst))) true + (q : ℝ≥0∞)⁻¹ := by
  classical
  intro q₀
  let μ₀ := ProbComp.eval (M.runLog fun r => pure (H₀ r))
  let pV := PMF.uniformOfFintype (TweakOut q C)
  let hit (z : G × List (HardQuery q C Idx × TweakOut q C)) : Bool :=
    decide (q₀ ∈ z.snd.map Prod.fst)
  let win (v : TweakOut q C) (z : G × List (HardQuery q C Idx × TweakOut q C)) : Bool :=
    decide (!(xprv.sk == 0 || v.delta == 0 || (xprv.sk + v.delta) == 0) ∧
      z.fst = (xprv.sk + v.delta) • g)
  let μ (v : TweakOut q C) :=
    ProbComp.eval (M.runLog fun r => pure (Function.update H₀ q₀ v r))
  have hpoint (v : TweakOut q C) :
      ((μ v).bind fun z => PMF.pure (win v z)) true ≤
        ((μ v).bind fun z => PMF.pure (hit z)) true +
          (μ₀.bind fun z => PMF.pure (win v z)) true := by
    simp only [PMF.bind_apply, PMF.pure_apply, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases hhit : hit z = true
    · cases hwin : win v z <;> simp [hhit]
    · have hμ : μ v z = μ₀ z := ProbOracleComp.eval_runLog_apply_eq_of_agree
        (fun r (hr : r ≠ q₀) => by rw [Function.update_of_ne hr]) M fun p hp hpeq =>
          hhit (decide_eq_true (List.mem_map.mpr ⟨p, hp, hpeq⟩))
      simp [hhit, hμ]
  have hsecond : (pV.bind fun v => μ₀.bind fun z => PMF.pure (win v z)) true ≤ (q : ℝ≥0∞)⁻¹ := by
    have hcomm : (pV.bind fun v => μ₀.bind fun z => PMF.pure (win v z)) =
        μ₀.bind fun z => pV.map fun v => win v z := by
      pmf_swap with z
      rfl
    rw [hcomm]
    exact PMF.bind_apply_le_on_support μ₀ fun z _ => tweak_guess_prob_le g hg xprv.sk z.fst
  exact (PMF.bind_apply_le_add_on_support pV true fun v _ => hpoint v).trans
    (add_le_add le_rfl hsecond)
end

private noncomputable def hardROMPredict {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (g : G) (xprv : ExtPrivKey q C) (i : Idx) : ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (guess, _) ← (adv (auxFn H)).runLog fun r => pure (H r)
    return decide
      (some guess =
        (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i).map fun ch => (toExtPubKey g ch).pk)

private noncomputable def hardROMHit {q : ℕ} {G C Idx : Type} [NeZero q]
    [Finite C] [Finite Idx] {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (xprv : ExtPrivKey q C) (i : Idx) : ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (_, log) ← (adv (auxFn H)).runLog fun r => pure (H r)
    return decide (⟨xprv.sk, xprv.chainCode, i⟩ ∈ log.map Prod.fst)

private theorem some_eq_ckdPrivHardened_map_pk_iff {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G]
    (g : G) (H : ZMod q → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (i : Idx) (guess : G) :
    (some guess = (ckdPrivHardened H xprv i).map fun ch => (toExtPubKey g ch).pk) ↔
      !(xprv.sk == 0 || (H xprv.sk xprv.chainCode i).delta == 0 ||
          (xprv.sk + (H xprv.sk xprv.chainCode i).delta) == 0) ∧
        guess = (xprv.sk + (H xprv.sk xprv.chainCode i).delta) • g := by
  dsimp only [ckdPrivHardened, toExtPubKey]
  split_ifs with hbad <;> simp [hbad]

private theorem succProbability_romPredict_le_hit {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (haux : open Classical in
      ∀ H v, auxFn (Function.update H ⟨xprv.sk, xprv.chainCode, i⟩ v) = auxFn H) :
    Game.succProbability (ProbComp.eval (hardROMPredict auxFn adv g xprv i)) ≤
      Game.succProbability (ProbComp.eval (hardROMHit auxFn adv xprv i)) + 1 / q := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype Idx := Fintype.ofFinite Idx
  let _ : Nonempty C := ⟨xprv.chainCode⟩
  let q₀ : HardQuery q C Idx := ⟨xprv.sk, xprv.chainCode, i⟩
  have hev : (ProbComp.eval (hardROMPredict auxFn adv g xprv i)) true ≤
      (ProbComp.eval (hardROMHit auxFn adv xprv i)) true + (q : ℝ≥0∞)⁻¹ := by
    simp only [hardROMPredict, hardROMHit, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    conv_lhs => rw [PMF.bind_uniformOfFintype_update q₀, PMF.bind_comm]
    conv_rhs =>
      arg 1
      rw [PMF.bind_uniformOfFintype_update q₀, PMF.bind_comm]
    refine PMF.bind_apply_le_add_const_on_support _ true fun H₀ _ => ?_
    simpa only [some_eq_ckdPrivHardened_map_pk_iff, q₀, Function.update_self, haux H₀] using
      runLog_update_le_hit_add H₀ g hg xprv i (adv (auxFn H₀))
  ennreal_to_nnreal [Game.succProbability, one_div] using hev

/-- Query-model hardened child-key prediction game: given `(toExtPubKey g xprv, i)` and query
access to a uniform random hardened tweak table `H`, the adversary tries to predict a valid
hardened child public key `(toExtPubKey g ch).pk` when `ckdPrivHardened H xprv i = some ch`. -/
@[expose] noncomputable def hardenedPredictGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (guess, _) ← (adv (toExtPubKey g xprv) i).runLog fun r => pure (H r)
    return decide
      (some guess =
        (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i).map fun ch => (toExtPubKey g ch).pk)

/-- Hit-event game for `hardenedPredictGame`: outputs `true` when the adversary queries `H` at
`⟨xprv.sk, xprv.chainCode, i⟩`. -/
@[expose] noncomputable def hardenedPredictHitGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (_, log) ← (adv (toExtPubKey g xprv) i).runLog fun r => pure (H r)
    return decide (⟨xprv.sk, xprv.chainCode, i⟩ ∈ log.map Prod.fst)

/-- Even with `toExtPubKey g xprv` (including `chainCode`) public, any ROM adversary predicting
a valid hardened child public key at index `i` succeeds with probability at most the oracle-hit
probability on `⟨xprv.sk, xprv.chainCode, i⟩` plus `1 / q`. -/
theorem succProbability_hardenedPredict_le_hit {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) ≤
      Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i adv)) + 1 / q :=
  succProbability_romPredict_le_hit (fun _ => toExtPubKey g xprv) (fun x => adv x i) g hg xprv i
    fun _ _ => rfl

/-- Query-model hardened sibling-key prediction game: given `(toExtPubKey g xprv, i, j)` and the
leaked hardened child derivation outcome `ckdPrivHardened H xprv i`, the adversary tries to predict
a valid distinct hardened sibling public key at index `j`. -/
@[expose] noncomputable def hardenedSiblingPredictGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → Option (ExtPrivKey q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let childI := ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i
    let (guess, _) ← (adv (toExtPubKey g xprv) i j childI).runLog fun r => pure (H r)
    return decide
      (some guess =
        (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv j).map fun ch => (toExtPubKey g ch).pk)

/-- Hit-event game for `hardenedSiblingPredictGame`: outputs `true` when the adversary queries
`H` at `⟨xprv.sk, xprv.chainCode, j⟩`. -/
@[expose] noncomputable def hardenedSiblingPredictHitGame {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → Option (ExtPrivKey q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  letI : Nonempty C := ⟨xprv.chainCode⟩
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let childI := ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i
    let (_, log) ← (adv (toExtPubKey g xprv) i j childI).runLog fun r => pure (H r)
    return decide (⟨xprv.sk, xprv.chainCode, j⟩ ∈ log.map Prod.fst)

/-- Even when `(pk, chainCode)` and a leaked hardened sibling `ckdPrivHardened H xprv i` are
given to the adversary, predicting a distinct hardened sibling public key (`i ≠ j`) succeeds with
probability at most the oracle-hit probability on `⟨xprv.sk, xprv.chainCode, j⟩` plus `1 / q`. -/
theorem succProbability_hardenedSiblingPredict_le_hit {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) {i j : Idx} (hne : i ≠ j)
    (adv : ExtPubKey G C → Idx → Idx → Option (ExtPrivKey q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j adv)) ≤
      Game.succProbability (ProbComp.eval (hardenedSiblingPredictHitGame g xprv i j adv)) +
        1 / q :=
  succProbability_romPredict_le_hit (fun H => ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i)
    (fun childI => adv (toExtPubKey g xprv) i j childI) g hg xprv j fun H v => by
    classical
    simp [ckdPrivHardened, Function.update, hne]

end HardenedROM

/-! ### PRF-Based Multi-Child Unhardened Unlinkability -/

section MultiChildPRF

/-- Encoded child extended public key `(pkWord, chainCode)`. -/
structure HDChildWord where
  /-- Bit-string encoding of the child public group element. -/
  pkWord : List Bool
  /-- Child chain code bits. -/
  chainCode : List Bool
  deriving DecidableEq

/-- Encoding of `HDChildWord` via `encProd encBits encBits`: `pkWord` (framed) followed by raw
`chainCode`, in declaration order with no tag bits. -/
enc_structure encHDChildWord : HDChildWord where
  pkWord : encBits,
  chainCode : encBits

/-- Encoded multi-child HD wallet output: root public key word and derived child words. -/
structure HDMultiChildSample where
  /-- Bit-string encoding of the parent public group element. -/
  parentPk : List Bool
  /-- Derived child extended public keys. -/
  children : List HDChildWord
  deriving DecidableEq

/-- Encoding of `HDMultiChildSample` via `encProd encBits (encList encHDChildWord)`: `parentPk`
(framed) followed by `children` (framed list of `encHDChildWord` entries), in declaration order
with no tag bits. -/
enc_structure encHDMultiChildSample : HDMultiChildSample where
  parentPk : encBits,
  children : (encList encHDChildWord)

private structure HDParentState where
  secParam : ℕ
  pkWord : List Bool

private enc_structure encHDParentState : HDParentState where
  secParam : encUnary,
  pkWord : encBits

/-- Fixed-length PRF query input built by self-delimiting padding of `pkWord` to `b` bits
followed by `idxWord`. -/
@[expose] def hdPRFInput (b : ℕ) (pkWord idxWord : List Bool) : List Bool :=
  Cslib.BitString.padWord b pkWord ++ idxWord

private theorem hdPRFInput_inj {b : ℕ} {pk₁ pk₂ idx₁ idx₂ : List Bool}
    (hpk₁ : pk₁.length ≤ b) (hpk₂ : pk₂.length ≤ b)
    (h : hdPRFInput b pk₁ idx₁ = hdPRFInput b pk₂ idx₂) :
    pk₁ = pk₂ ∧ idx₁ = idx₂ := by
  have hlen : (Cslib.BitString.padWord b pk₁).length =
      (Cslib.BitString.padWord b pk₂).length := by
    rw [Cslib.BitString.length_padWord hpk₁, Cslib.BitString.length_padWord hpk₂]
  obtain ⟨hp, hi⟩ := List.append_inj h hlen
  exact ⟨Cslib.BitString.word_eq_of_padWord_eq hp, hi⟩

/-- PRF-backed unhardened tweak function: evaluates `family cc (hdPRFInput b (F.encode d pk) idx)`
and splits the reply into a scalar tweak modulo `F.order d` and the child chain code. -/
@[expose] def hdPRFTweak (F : PrimeOrderGroupFamily) (b tweakLen : ℕ)
    (family : List Bool → List Bool → List Bool) (d : F.Desc) (pk : F.Carrier d)
    (cc idxWord : List Bool) : TweakOut (F.order d) (List Bool) :=
  let raw := family cc (hdPRFInput b (F.encode d pk) idxWord)
  ⟨(Cslib.BitString.binaryValue (raw.take tweakLen) : ZMod (F.order d)), raw.drop tweakLen⟩

/-- Real multi-child unhardened HD wallet ensemble sampling a nonzero master scalar via
`F.sampleNonzeroExp`, secret chain code `cc ← BitString.sampleList n`, and keeping the valid
(`some`) children derived by `ckdPub` with `hdPRFTweak`. -/
@[expose] noncomputable def hdRealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let d := desc n
    let skNat ← F.sampleNonzeroExp n d
    let cc ← BitString.sampleList n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    let xpub : ExtPubKey (F.Carrier d) (List Bool) := ⟨pk, cc⟩
    let children := (List.ofFn fun i : Fin (ℓ n) =>
      ckdPub (F.generator d) (hdPRFTweak F (bound n) (tweakLen n) family d) xpub
        (List.ofFn (indices n i))).filterMap fun ch? =>
      ch?.map fun ch => HDChildWord.mk (F.encode d ch.pk) ch.chainCode
    return encHDMultiChildSample ⟨F.encode d pk, children⟩

/-- Ideal multi-child ensemble pairing a nonzero master public key (`F.sampleNonzeroExp`) with
`ℓ n` independent uniform child draws `u_i • g` and `ccLen n`-bit child chain codes filtered by
BIP-32 non-identity (`u_i ≠ 0`) and non-zero-tweak (`u_i • g ≠ pk`) validity. -/
@[expose] noncomputable def hdIdealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (ccLen ℓ : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleNonzeroExp n (desc n))).bind fun skNat =>
    let d := desc n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    (PMF.iid
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList (ccLen n)).map fun randCC =>
          if u == 0 || u • F.generator d == pk then none
          else some (HDChildWord.mk (F.encode d (u • F.generator d)) randCC)) (ℓ n)).map
      fun children =>
        encHDMultiChildSample ⟨F.encode d pk, (List.ofFn children).filterMap id⟩

/-- Every sample supported by `hdRealChildren` encodes a nonzero master public key and at most
`ℓ n` derived children, none of which is the identity or collides with `parentPk`. -/
theorem mem_support_hdRealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) {w : List Bool}
    (hw : w ∈ (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n).support) :
    ∃ s : HDMultiChildSample, w = encHDMultiChildSample s ∧ s.children.length ≤ ℓ n ∧
      s.parentPk ≠ F.encode (desc n) 0 ∧
      ∀ ch ∈ s.children, ch.pkWord ≠ F.encode (desc n) 0 ∧ ch.pkWord ≠ s.parentPk := by
  supp_cases hw [hdRealChildren] with ⟨skNat, hsk, cc, -, rfl⟩
  set d := desc n
  have hsk0 : (skNat : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsk
  have hpk0 : (skNat : ZMod (F.order d)) • F.generator d ≠ 0 :=
    mt (fun h => F.smul_generator_injective d (by simpa only [zero_smul] using h)) hsk0
  refine ⟨_, rfl, (List.length_filterMap_le _ _).trans (by simp),
    mt (F.encode_injective d ·) hpk0, fun ch hch => ?_⟩
  rw [List.mem_filterMap] at hch
  obtain ⟨ch?, hmem, hmap⟩ := hch
  rw [Option.map_eq_some_iff] at hmap
  obtain ⟨extCh, rfl, rfl⟩ := hmap
  rw [List.mem_ofFn] at hmem
  obtain ⟨i, hckd⟩ := hmem
  obtain ⟨_, hdelta, hchPk, hchEq⟩ := pk_ne_zero_of_ckdPub_eq_some hckd
  refine ⟨mt (F.encode_injective d ·) hchPk, mt (F.encode_injective d ·) ?_⟩
  intro heq
  rw [hchEq] at heq
  have h0 : (hdPRFTweak F (bound n) (tweakLen n) family d _ cc
      (List.ofFn (indices n i))).delta • F.generator d = 0 :=
    add_left_cancel (heq.trans (add_zero _).symm)
  exact hdelta (F.smul_generator_injective d (by simpa only [zero_smul] using h0))

/-- Every sample supported by `hdIdealChildren` encodes a nonzero master public key and at most
`ℓ n` children, none of which is the identity or collides with `parentPk`. -/
theorem mem_support_hdIdealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (ccLen ℓ : ℕ → ℕ) (n : ℕ) {w : List Bool}
    (hw : w ∈ (hdIdealChildren F desc ccLen ℓ n).support) :
    ∃ s : HDMultiChildSample, w = encHDMultiChildSample s ∧ s.children.length ≤ ℓ n ∧
      s.parentPk ≠ F.encode (desc n) 0 ∧
      ∀ ch ∈ s.children, ch.pkWord ≠ F.encode (desc n) 0 ∧ ch.pkWord ≠ s.parentPk := by
  supp_cases hw [hdIdealChildren] with ⟨skNat, hsk, children, hchSupp, rfl⟩
  set d := desc n
  have hsk0 : (skNat : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsk
  have hpk0 : (skNat : ZMod (F.order d)) • F.generator d ≠ 0 :=
    mt (fun h => F.smul_generator_injective d (by simpa only [zero_smul] using h)) hsk0
  refine ⟨_, rfl, (List.length_filterMap_le _ _).trans (by simp),
    mt (F.encode_injective d ·) hpk0, fun ch hch => ?_⟩
  rw [List.mem_filterMap] at hch
  obtain ⟨opt, hmem, hopt⟩ := hch
  rw [id_eq] at hopt
  subst hopt
  rw [List.mem_ofFn] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [PMF.mem_support_iid_iff] at hchSupp
  have hslot := hchSupp i
  rw [hi] at hslot
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_uniformOfFintype, true_and] at hslot
  obtain ⟨u, randCC, -, hite⟩ := hslot
  split_ifs at hite with hbad
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
  obtain rfl := Option.some.inj hite
  exact ⟨mt (fun h => F.smul_generator_injective d
    (by simpa only [zero_smul] using F.encode_injective d h)) hbad.1,
    mt (F.encode_injective d ·) hbad.2⟩

private noncomputable def hdSampleParent (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (n : ℕ) : ProbComp HDParentState := do
  let skNat ← F.sampleNonzeroExp n (desc n)
  let pkWord := F.smul (desc n, skNat, F.encode (desc n) (F.generator (desc n)))
  return ⟨n, pkWord⟩

private noncomputable def hdQueryChildren (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (st : HDParentState) :
    FunctionOracleComp Unit (List (List Bool)) :=
  (List.ofFn fun i : Fin (ℓ st.secParam) =>
    hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i))).mapM fun q =>
      List.take (tweakLen st.secParam + ccLen st.secParam) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)

private def hdBuildChildrenWord (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen : ℕ → ℕ) (st : HDParentState) (replies : List (List Bool)) : List Bool :=
  let d := desc st.secParam
  let genWord := F.encode d (F.generator d)
  let zeroWord := F.smul (d, 0, genWord)
  let children := replies.flatMap fun raw =>
    let deltaNat := Cslib.BitString.binaryValue (raw.take (tweakLen st.secParam))
    let deltaWord := F.smul (d, deltaNat, genWord)
    let childPkWord := F.add (d, st.pkWord, deltaWord)
    if st.pkWord == zeroWord || deltaWord == zeroWord || childPkWord == zeroWord then []
    else [HDChildWord.mk childPkWord (raw.drop (tweakLen st.secParam))]
  encHDMultiChildSample ⟨st.pkWord, children⟩

/-- Explicit PRF distinguisher bridging `hdRealChildren` and the uniform-table intermediate. -/
noncomputable def hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) :
    OracleDistinguisher := fun n _ => do
  let st ← ProbOracleComp.sample (hdSampleParent F desc n)
  let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
  ProbOracleComp.sample (A st.secParam (hdBuildChildrenWord F desc tweakLen st replies))

private theorem isPPTOn_hdSampleParent (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    IsPPTOn encUnary encHDParentState (hdSampleParent F desc) := by
  unfold hdSampleParent
  realize_ppt

private theorem computableInPolyTime_hdBuildChildrenWord
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (tweakLen : ℕ → ℕ)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : HDParentState × List (List Bool) =>
        hdBuildChildrenWord F desc tweakLen p.fst p.snd)
      (encProd encHDParentState (encList encBits)) encBits := by
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_add
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d)) F.encDesc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.bitsBinaryValue
  have _ : ComputableInPolyTime encHDMultiChildSample encHDMultiChildSample encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  unfold hdBuildChildrenWord
  realize_ppt

private theorem isOraclePPTOn_hdQueryChildren
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary
        (encList encBits)) :
    IsOraclePPTOn (Operation := Unit) encHDParentState (encList encBits)
      (hdQueryChildren bound tweakLen ccLen idxLen ℓ indices) := by
  have hqList : ComputableInPolyTime
      (fun st : HDParentState => List.ofFn fun i : Fin (ℓ st.secParam) =>
        hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i)))
      encHDParentState (encList encBits) := by
    have hpad : ComputableInPolyTime
        (fun q : HDParentState × List Bool =>
          Cslib.BitString.padWord (bound q.fst.secParam) q.fst.pkWord)
        (encProd encHDParentState encBits) encBits :=
      ComputableInPolyTime.bitsPadWord (by realize_ppt) (by realize_ppt)
    have hstep : ComputableInPolyTime
        (fun q : HDParentState × List Bool =>
          hdPRFInput (bound q.fst.secParam) q.fst.pkWord q.snd)
        (encProd encHDParentState encBits) encBits := by
      unfold hdPRFInput
      realize_ppt
    simpa only [List.map_ofFn, Function.comp_def] using
      (show ComputableInPolyTime
          (fun st : HDParentState => List.ofFn fun i : Fin (ℓ st.secParam) =>
            List.ofFn (indices st.secParam i)) encHDParentState (encList encBits) by
        realize_ppt).mapWithInput hstep
  unfold hdQueryChildren
  exact IsOraclePPTOn.mapM_query_take () hqList (by realize_ppt)

/-- For every uniform strict PPT distinguisher `A`, `hdToPRFDistinguisher` is uniform strict
oracle PPT whenever `desc`, `bound`, `tweakLen`, `ccLen`, and the index schedule are deterministic
polynomial time. -/
theorem isOraclePPT_hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  have hqc := isOraclePPTOn_hdQueryChildren bound tweakLen ccLen idxLen ℓ indices hbound htweak hcc
    hidx
  have hsp := isPPTOn_hdSampleParent F desc hdesc
  have hbw := computableInPolyTime_hdBuildChildrenWord F desc tweakLen hdesc htweak
  unfold hdToPRFDistinguisher
  realize_ppt

private noncomputable def hdToPRFPrefix (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) :
    ℕ → FunctionOracleComp Unit (ℕ × List Bool) := fun n => do
  let st ← ProbOracleComp.sample (hdSampleParent F desc n)
  let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
  return (st.secParam, hdBuildChildrenWord F desc tweakLen st replies)

private theorem isQueryBounded_hdQueryChildren (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (st : HDParentState) :
    (hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st).IsQueryBounded (ℓ st.secParam) := by
  have hmap := OracleComp.IsCostBounded.mapM (n := 1)
    (inputs := List.ofFn fun i : Fin (ℓ st.secParam) =>
      hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i)))
    (program := fun q => List.take (tweakLen st.secParam + ccLen st.secParam) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q))
    fun q _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  simpa only [hdQueryChildren, List.length_ofFn, mul_one] using hmap

/-- Every execution of `hdToPRFDistinguisher` makes at most `ℓ n` external PRF queries. -/
theorem isQueryBounded_hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher)
    (n : ℕ) (aux : List Bool) :
    (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n aux).IsQueryBounded
      (ℓ n) := by
  simp only [hdToPRFDistinguisher, hdSampleParent, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  simpa only [Nat.zero_add, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.sample _).bind fun skNat =>
      (isQueryBounded_hdQueryChildren bound tweakLen ccLen idxLen ℓ indices
        ⟨n, F.smul (desc n, skNat, F.encode (desc n) (F.generator (desc n)))⟩).bind
        fun _ => ProbOracleComp.IsQueryBounded.sample _

/-- Factor `hdToPRFDistinguisher` through an `A`-independent `IsOraclePPTOn` prefix program
depending only on `n`. -/
theorem exists_hdToPRFPrefix_isOraclePPTOn (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
      encUnary (encList encBits)) :
    ∃ prefixProg : ℕ → FunctionOracleComp Unit (ℕ × List Bool),
      IsOraclePPTOn (Operation := Unit) encUnary (encProd encUnary encBits) prefixProg ∧
        (∀ n (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' p,
          (p, s') ∈ (ProbOracleComp.runWith oracle (prefixProg n) s).support → p.1 = n) ∧
        (∀ (A : Crypto.Distinguisher) (n : ℕ) (aux : List Bool),
          hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n aux = do
            let p ← prefixProg n
            ProbOracleComp.sample (A p.1 p.2)) := by
  have hqc := isOraclePPTOn_hdQueryChildren bound tweakLen ccLen idxLen ℓ indices hbound htweak hcc
    hidx
  have hsp := isPPTOn_hdSampleParent F desc hdesc
  have hbw := computableInPolyTime_hdBuildChildrenWord F desc tweakLen hdesc htweak
  refine ⟨hdToPRFPrefix F desc bound tweakLen ccLen idxLen ℓ indices, ?_,
    fun n State oracle s s' p hp => ?_, fun A n _ => ?_⟩
  · unfold hdToPRFPrefix
    realize_ppt
  · supp_cases hp [hdToPRFPrefix, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure] with ⟨st, hst, replies, -, hmk⟩
    obtain ⟨a, ha, rfl⟩ := hst
    supp_cases ha [hdSampleParent] with ⟨skNat, -, rfl⟩
    exact congrArg Prod.fst hmk.1
  · simp [hdToPRFPrefix, hdToPRFDistinguisher, bind_assoc]

private theorem length_hdPRFInput {b idxLen : ℕ} {pkWord : List Bool}
    (hpklen : pkWord.length ≤ b) (idx : BitString idxLen) :
    (hdPRFInput b pkWord (List.ofFn idx)).length = (2 * b + 1) + idxLen := by
  simp [hdPRFInput, Cslib.BitString.length_padWord hpklen]

private def hdChildOfRaw (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : F.Carrier d)
    (tLen : ℕ) (raw : List Bool) : Option HDChildWord :=
  let delta := (Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d))
  if pk == 0 || delta == 0 || (pk + delta • F.generator d) == 0 then none
  else some (HDChildWord.mk (F.encode d (pk + delta • F.generator d)) (raw.drop tLen))

private theorem hdBuildRawStep_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (tLen : ℕ)
    (pk : F.Carrier d) (raw : List Bool) :
    (let genWord := F.encode d (F.generator d)
     let zeroWord := F.smul (d, 0, genWord)
     let deltaNat := Cslib.BitString.binaryValue (raw.take tLen)
     let deltaWord := F.smul (d, deltaNat, genWord)
     let childPkWord := F.add (d, F.encode d pk, deltaWord)
     if F.encode d pk == zeroWord || deltaWord == zeroWord || childPkWord == zeroWord then []
     else [HDChildWord.mk childPkWord (raw.drop tLen)]) =
      (hdChildOfRaw F d pk tLen raw).toList := by
  have hz : F.smul (d, 0, F.encode d (F.generator d)) = F.encode d 0 := by
    simp [F.smul_encode]
  have hd : F.smul (d, Cslib.BitString.binaryValue (raw.take tLen), F.encode d (F.generator d)) =
      F.encode d ((Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d)) •
        F.generator d) :=
    F.smul_encode d _ _
  have h1 : (F.encode d pk == F.encode d 0) = (pk == 0) :=
    Bool.eq_iff_iff.mpr (by simp [(F.encode_injective d).eq_iff])
  have h2 :
      (F.encode d ((Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d)) •
        F.generator d) == F.encode d 0) =
      ((Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d)) == 0) :=
    Bool.eq_iff_iff.mpr (by
      simp [(F.encode_injective d).eq_iff,
        smul_eq_zero_iff_of_injective (F.smul_generator_injective d)])
  have h3 :
      (F.encode d (pk + (Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d)) •
        F.generator d) == F.encode d 0) =
      ((pk + (Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d)) •
        F.generator d) == 0) :=
    Bool.eq_iff_iff.mpr (by simp [(F.encode_injective d).eq_iff])
  dsimp only [hdChildOfRaw]
  rw [hz, hd, F.add_encode, h1, h2, h3]
  split_ifs <;> rfl

private theorem flatMap_ofFn_eq_filterMap {α β γ : Type*} {k : ℕ} (g : Fin k → α)
    (step : α → List γ) (f : Fin k → Option β) (m : β → γ)
    (h : ∀ i, step (g i) = ((f i).map m).toList) :
    (List.ofFn g).flatMap step = (List.ofFn f).filterMap (Option.map m) := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, h 0,
      ih (fun i => g i.succ) (fun i => f i.succ) (fun i => h i.succ)]
    cases f 0 <;> rfl

private theorem eval_run_hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (resp : List Bool → List Bool)
    (hresp : ∀ q, q.length = (2 * bound n + 1) + idxLen n →
      (resp q).length ≤ tweakLen n + ccLen n) :
    ProbComp.eval
        ((hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n []).run
          fun request => pure (resp request.2)) =
      (ProbComp.eval (F.sampleNonzeroExp n (desc n))).bind fun skNat =>
        let d := desc n
        let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
        ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk,
          (List.ofFn fun i : Fin (ℓ n) =>
            hdChildOfRaw F d pk (tweakLen n)
              (resp (hdPRFInput (bound n) (F.encode d pk) (List.ofFn (indices n i))))).filterMap
            id⟩)) := by
  simp only [hdToPRFDistinguisher, hdSampleParent, hdQueryChildren, hdBuildChildrenWord,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_mapM,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, List.mapM_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.map_ofFn]
  refine congrArg (PMF.bind _) (funext fun skNat => ?_)
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  rw [F.smul_encode d skNat (F.generator d)]
  refine congrArg (fun l => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, l⟩))) ?_
  rw [show (id : Option HDChildWord → Option HDChildWord) = Option.map id from
    funext fun x => by cases x <;> rfl]
  exact flatMap_ofFn_eq_filterMap _ _ _ id fun i => by
    simp only [Function.comp_def, Option.map_id_fun, id_eq,
      List.take_of_length_le (hresp _ (length_hdPRFInput (hbound _) (indices n i)))]
    exact hdBuildRawStep_eq F d (tweakLen n) pk _

private theorem eval_prfRealGame_hdToPRF (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n) :
    ProbComp.eval
        (prfRealGame (fun m => (2 * bound m + 1) + idxLen m) family
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n) =
      distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n) := by
  simp only [prfRealGame, hdRealChildren, distinguishingGame_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_bind,
    PMF.pure_bind]
  rw [PMF.bind_congr_on_support _ _ _ fun cc hcc =>
    eval_run_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n hbound
      (prfOracle family ((2 * bound n + 1) + idxLen n) cc) fun q hq => by
        simp only [prfOracle, hq, ↓reduceIte]
        exact hlen cc q (BitString.length_of_mem_support_uniformList hcc) hq]
  pmf_swap with skNat
  refine PMF.bind_congr_on_support _ _ _ fun cc _ =>
    congrArg (fun l => ProbComp.eval (A n (encHDMultiChildSample ⟨_, l⟩))) ?_
  rw [show (fun ch? : Option (ExtPubKey (F.Carrier (desc n)) (List Bool)) =>
        ch?.map fun ch => HDChildWord.mk (F.encode (desc n) ch.pk) ch.chainCode) =
      id ∘ Option.map (fun ch => HDChildWord.mk (F.encode (desc n) ch.pk) ch.chainCode) from rfl,
    ← List.filterMap_map, List.map_ofFn]
  refine congrArg (List.filterMap id) (List.ofFn_inj.mpr (funext fun i => ?_))
  simp only [Function.comp_def, prfOracle, length_hdPRFInput (hbound _) (indices n i),
    ↓reduceIte, hdChildOfRaw, ckdPub, hdPRFTweak]
  split_ifs with h <;> simp [h]

private noncomputable def hdIdealOne (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : F.Carrier d)
    (tLen cLen : ℕ) : PMF (Option HDChildWord) :=
  (BitString.uniformList (tLen + cLen)).map (hdChildOfRaw F d pk tLen)

private noncomputable def hdIdealPRFChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen ccLen ℓ : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleNonzeroExp n (desc n))).bind fun skNat =>
    let d := desc n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    (PMF.iid (hdIdealOne F d pk (tweakLen n) (ccLen n)) (ℓ n)).map fun children =>
      encHDMultiChildSample ⟨F.encode d pk, (List.ofFn children).filterMap id⟩

private def hdPRFQEmb {b idxLen k : ℕ} (pkWord : List Bool) (indices : Fin k ↪ BitString idxLen)
    (hpklen : pkWord.length ≤ b) : Fin k ↪ BitString ((2 * b + 1) + idxLen) where
  toFun i := BitString.ofList _ (hdPRFInput b pkWord (List.ofFn (indices i)))
  inj' i j hij := by
    dsimp only at hij
    have heq := congrArg List.ofFn hij
    rw [BitString.ofFn_ofList (length_hdPRFInput hpklen (indices i)),
      BitString.ofFn_ofList (length_hdPRFInput hpklen (indices j))] at heq
    have hinj := (hdPRFInput_inj hpklen hpklen heq).right
    exact indices.injective (by
      simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList idxLen) hinj)

private theorem eval_prfIdealGame_hdToPRF (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n) :
    ProbComp.eval
        (prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
          (fun m => tweakLen m + ccLen m)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n) =
      distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n) := by
  classical
  simp only [prfIdealGame, hdIdealPRFChildren, distinguishingGame_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.monad_bind_eq_bind]
  rw [PMF.bind_congr_on_support _ _ _ fun table _ =>
    eval_run_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n hbound
      (randomFunctionOracle ((2 * bound n + 1) + idxLen n) table) fun q hq => by
        simp only [randomFunctionOracle, hq, ↓reduceIte, List.length_ofFn, le_rfl]]
  pmf_swap with skNat
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hpull : (PMF.uniformOfFintype
        (BitString ((2 * bound n + 1) + idxLen n) → BitString (tweakLen n + ccLen n))).map
        ((fun vals i => hdChildOfRaw F d pk (tweakLen n) (List.ofFn (vals i))) ∘
          fun table i => table (hdPRFQEmb (F.encode d pk) (indices n) (hbound pk) i)) =
      PMF.iid (hdIdealOne F d pk (tweakLen n) (ccLen n)) (ℓ n) := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding,
      ← PMF.iid_uniformOfFintype,
      ← PMF.iid_map (g := fun b => hdChildOfRaw F d pk (tweakLen n) (List.ofFn b)),
      hdIdealOne, BitString.uniformList, PMF.map_comp]
    rfl
  rw [PMF.bind_map, ← hpull, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun table =>
    congrArg (fun c => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, c⟩))) ?_)
  simp only [Function.comp_def, hdPRFQEmb, randomFunctionOracle,
    length_hdPRFInput (hbound _), ↓reduceIte]
  rfl

private theorem closeTo_hdIdealOne (F : PrimeOrderGroupFamily) (d : F.Desc) {pk : F.Carrier d}
    (hpk : pk ≠ 0) (tLen cLen : ℕ) :
    CloseTo (hdIdealOne F d pk tLen cLen)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList cLen).map fun randCC =>
          if u == 0 || u • F.generator d == pk then none
          else some (HDChildWord.mk (F.encode d (u • F.generator d)) randCC))
      ((F.order d : ℝ≥0) / 2 ^ tLen : ℝ≥0∞) := by
  let slot (x : F.Carrier d) (cc : List Bool) : Option HDChildWord :=
    if x == 0 || x == pk then none else some (HDChildWord.mk (F.encode d x) cc)
  have hsmul0 (u : ZMod (F.order d)) : (u • F.generator d == 0) = (u == 0) :=
    Bool.eq_iff_iff.mpr (by simp [smul_eq_zero_iff_of_injective (F.smul_generator_injective d)])
  have hcond (delta : ZMod (F.order d)) :
      (pk == 0 || delta == 0 || (pk + delta • F.generator d) == 0) =
        ((pk + delta • F.generator d) == 0 || (pk + delta • F.generator d) == pk) := by
    rw [beq_eq_false_iff_ne.mpr hpk, Bool.false_or, ← hsmul0 delta,
      show ((pk + delta • F.generator d) == pk) = (delta • F.generator d == 0) from
        Bool.eq_iff_iff.mpr (by simp), Bool.or_comm]
  have hleft : hdIdealOne F d pk tLen cLen =
      ((ProbComp.eval (ProbComp.sampleModNat tLen (F.order d))).map
          (Nat.cast : ℕ → ZMod (F.order d))).bind fun delta =>
        (BitString.uniformList cLen).map (slot (pk + delta • F.generator d)) := by
    simp only [hdIdealOne, hdChildOfRaw, hcond, PMF.map, Function.comp_def]
    rw [BitString.uniformList_bind_split tLen cLen fun front back =>
      PMF.pure (slot (pk + (Cslib.BitString.binaryValue front : ZMod (F.order d)) •
        F.generator d) back)]
    simp only [ProbComp.sampleModNat, ProbComp.sampleBinaryNat, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      ZMod.natCast_mod]
  rw [hleft]
  have hright := F.uniform_smul_generator_add d pk fun x =>
    (BitString.uniformList cLen).map (slot x)
  simpa only [add_comm pk, hright, slot, hsmul0, ENNReal.coe_natCast] using
    (Cslib.Probability.closeTo_uniform_sampleModNat tLen (F.order d)).symm.bind_left
      (fun delta => (BitString.uniformList cLen).map (slot (pk + delta • F.generator d)))

private theorem distinguishingGame_bind_iid_filterMap {α : Type} (μ : PMF α)
    (step : α → PMF (Option HDChildWord)) (word : α → List Bool) (k : ℕ)
    (D : List Bool → ProbComp Bool) :
    distinguishingGame
        (μ.bind fun a => (PMF.iid (step a) k).map fun ch =>
          encHDMultiChildSample ⟨word a, (List.ofFn ch).filterMap id⟩) D =
      μ.bind fun a => (PMF.iid (step a) k).bind fun ch =>
        ProbComp.eval (D (encHDMultiChildSample ⟨word a, (List.ofFn ch).filterMap id⟩)) := by
  rw [distinguishingGame_eq_bind]
  exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_map _ _ _))

private theorem advantage_hdIdealPRF_ideal_le (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen ccLen ℓ : ℕ → ℕ) (A : Crypto.Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n))
        (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
      (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
  rw [hdIdealPRFChildren, hdIdealChildren,
    distinguishingGame_bind_iid_filterMap _ _ _ (ℓ n) (A n),
    distinguishingGame_bind_iid_filterMap _ _ _ (ℓ n) (A n)]
  refine Game.advantage_bind_le_of_support _ _ _ fun skNat hsk => ?_
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hpk : pk ≠ 0 := mt (fun h => F.smul_generator_injective d
    (by simpa only [zero_smul] using h)) (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsk)
  have hcoe := Game.coe_advantage_bind_le_of_closeTo
    ((closeTo_hdIdealOne F d hpk (tweakLen n) (ccLen n)).iid (ℓ n))
    (fun ch => ProbComp.eval (A n
      (encHDMultiChildSample ⟨F.encode d pk, (List.ofFn ch).filterMap id⟩)))
  ennreal_to_nnreal using hcoe

/-- Concrete multi-child unhardened unlinkability bound: the distinguishing advantage of any
`A` between `hdRealChildren` and `hdIdealChildren` is at most `hdToPRFDistinguisher`'s PRF
advantage plus `ℓ n * (F.order (desc n) / 2 ^ tweakLen n)`. -/
theorem advantage_hdMultiChild_le (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => (2 * bound m + 1) + idxLen m) family
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n))
        (ProbComp.eval (prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
          (fun m => tweakLen m + ccLen m)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n)) +
      (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
  rw [← eval_prfRealGame_hdToPRF F desc bound tweakLen ccLen idxLen ℓ family indices A n
      hbound hlen]
  have h2 := advantage_hdIdealPRF_ideal_le F desc tweakLen ccLen ℓ A n
  rw [← eval_prfIdealGame_hdToPRF F desc bound tweakLen ccLen idxLen ℓ indices A n hbound] at h2
  game_trans _ using [le_rfl, h2]

/-- Multi-child unhardened unlinkability: when `family` is a `PseudorandomFunctionOver` and the
per-step modular rounding error `ℓ n * F.order (desc n) / 2 ^ tweakLen n` is negligible,
`hdRealChildren` and `hdIdealChildren` are computationally indistinguishable. -/
theorem hdRealChildren_indistinguishable (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_pt : ComputableInPolyTime bound encUnary encUnary)
    (htweak_pt : ComputableInPolyTime tweakLen encUnary encUnary)
    (hidx_pt : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hbound : ∀ n (x : F.Carrier (desc n)), (F.encode (desc n) x).length ≤ bound n)
    (hfamily : PseudorandomFunctionOver
      (fun m => (2 * bound m + 1) + idxLen m) (fun m => tweakLen m + ccLen m) family)
    (hneg : Negligible fun n => (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n)) :
    ComputationallyIndistinguishable
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
      (hdIdealChildren F desc ccLen ℓ) := by
  let inLen (m : ℕ) := (2 * bound m + 1) + idxLen m
  let q₀ (n : ℕ) : List Bool :=
    hdPRFInput (bound n) [] ((List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)).headD [])
  let ccLen' (n : ℕ) : ℕ := (family (List.replicate n false) (q₀ n)).length - tweakLen n
  have hq₀_pt : ComputableInPolyTime q₀ encUnary encBits := by
    have _ : ComputableInPolyTime
        (fun n => (List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)).headD [])
        encUnary encBits := (ComputableInPolyTime.headD []).comp hidx_pt
    have _ : ComputableInPolyTime (fun n => Cslib.BitString.padWord (bound n) [])
        encUnary encBits := ComputableInPolyTime.bitsPadWord hbound_pt (by realize_ppt)
    unfold q₀ hdPRFInput
    realize_ppt
  have hcc'_pt : ComputableInPolyTime ccLen' encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((prfOutLen_polyTime_of_query hfamily.polyTime hq₀_pt fun _ => rfl).prod htweak_pt)
  have hcc_eq (n : ℕ) (hpos : 0 < ℓ n) : ccLen' n = ccLen n := by
    have hqlen : (q₀ n).length = inLen n := by
      simpa only [q₀, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn, hpos,
        ↓reduceDIte, Option.getD_some] using
        length_hdPRFInput (Nat.zero_le (bound n)) (indices n ⟨0, hpos⟩)
    have hlen : (family (List.replicate n false) (q₀ n)).length = tweakLen n + ccLen n := by
      simpa only [List.length_replicate] using
        hfamily.length_eq (List.replicate n false) (q₀ n) (by simpa only [List.length_replicate])
    simp only [ccLen', hlen, Nat.add_sub_cancel_left]
  intro A hA
  let D := hdToPRFDistinguisher F desc bound tweakLen ccLen' idxLen ℓ indices A
  have _ := hfamily.secure D
    (isOraclePPT_hdToPRFDistinguisher F desc bound tweakLen ccLen' idxLen ℓ indices A
      hdesc hbound_pt htweak_pt hcc'_pt hidx_pt hA)
  have hle (n : ℕ) :
      Game.advantage
          (distinguishingGame
            (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
          (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
        Game.advantage (ProbComp.eval (prfRealGame inLen family D n))
          (ProbComp.eval (prfIdealGame inLen (fun m => tweakLen m + ccLen m) D n)) +
        (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
    by_cases hpos : 0 < ℓ n
    · have hboundN := advantage_hdMultiChild_le F desc bound tweakLen ccLen' idxLen ℓ family
        indices A n (hbound n) fun key query hkey hq => by
          subst hkey
          rw [hcc_eq _ hpos]
          exact (hfamily.length_eq key query hq).le
      have hprf : prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
            (fun m => tweakLen m + ccLen' m)
            (hdToPRFDistinguisher F desc bound tweakLen ccLen' idxLen ℓ indices A) n =
          prfIdealGame inLen (fun m => tweakLen m + ccLen m) D n :=
        congrArg (fun c => prfIdealGame inLen (fun _ => tweakLen n + c) D n) (hcc_eq n hpos)
      rw [hprf] at hboundN
      simpa only [hdIdealChildren, hcc_eq n hpos] using hboundN
    · have hzero : ℓ n = 0 := Nat.eq_zero_of_not_pos hpos
      have heq : hdRealChildren F desc bound tweakLen idxLen ℓ family indices n =
          hdIdealChildren F desc ccLen ℓ n := by
        simp only [hdRealChildren, hdIdealChildren, List.ofFn_eq_nil_iff.mpr hzero,
          List.filterMap_nil, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def,
          PMF.bind_const]
      rw [heq, Game.advantage_self]
      exact zero_le
  negligible using hle

end MultiChildPRF

end Cslib.Crypto.Protocols.HDWallet
