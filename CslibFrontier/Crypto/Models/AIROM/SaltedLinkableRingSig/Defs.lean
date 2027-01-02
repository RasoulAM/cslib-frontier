/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Linkable Ring Signatures: Scheme, Correctness, and Linkability

This module defines a CryptoNote / LSAG-style linkable ring signature over a salted random oracle
`H : Salt x (Tg + ChalIn) -> R`. The oracle is used in two roles, separated by the left and right
summands of its domain:

* the *tag-point hash* `h(pk) = toPt (H (a, inl (tagImg pk)))`, which yields the deterministic key
  image `I = sk * h(pk)` of the signer with public key `pk = sk * g`;
* the *ring-challenge hash* `toSc (H (a, inr (ring, I, m, L, R)))`, which drives the cyclic
  challenge chain `c (j + 1) = Hs (s j * g + c j * ring j, s j * h(ring j) + c j * I)`.

A signature `(I, c0, s)` is accepted when the chain started at position `0` with challenge `c0`
returns to `c0` after one full turn around the ring. All definitions are pure functions of the
oracle `H`; the oracle-query versions used in security experiments live in
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Comp`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLRSSpec`: generator `g`, oracle-output decoders `toPt`, `toSc`, and the
  public-key tag encoding `tagImg`.
* `Cslib.Crypto.AIROM.SaltedLRSDomain`: random-oracle domain `Salt x (Tg + ChalIn)`.
* `Cslib.Crypto.AIROM.SaltedLRSSig`: signatures `(keyImage, c0, resp)`.
* `Cslib.Crypto.AIROM.saltedLrsKeyImage`, `Cslib.Crypto.AIROM.saltedLrsWalk`,
  `Cslib.Crypto.AIROM.saltedLrsVerify`, `Cslib.Crypto.AIROM.saltedLrsSign`,
  `Cslib.Crypto.AIROM.saltedLrsLink`: key images, the challenge walk, verification, honest signing,
  and linking.
* `Cslib.Crypto.AIROM.SaltedLRSBinds`: a signature is bound to a public key `pk = x * g` of its
  ring when its key image is `x * h(pk)`.

## Main results

* `Cslib.Crypto.AIROM.saltedLrsVerify_sign`: exact verification correctness of honest signatures
  at every signer position, for every oracle `H`, salt, message, nonce, and filler responses.
* `Cslib.Crypto.AIROM.keyImage_saltedLrsSign`, `Cslib.Crypto.AIROM.saltedLrsLink_sign_sign`:
  linkability correctness; any two honest signatures by the same secret key link, across arbitrary
  rings (of arbitrary sizes), messages, positions, and nonces.
* `Cslib.Crypto.AIROM.saltedLrsLink_of_binds`: deterministic key-image uniqueness for
  `SaltedLRSBinds`; for a nonzero generator in a torsion-free module over a domain, two signatures
  bound to the same public key share the same key image and link. Verification-to-binding
  linkability soundness (extracting a `SaltedLRSBinds` witness from a verifying signature via
  forking) is not formalized and remains open.
-/

namespace Cslib.Crypto.AIROM

open Fin.NatCast Fin.CommRing

/-! ### Scheme Parameters and Pure Oracle Helpers -/

/-- Public parameters of the salted linkable ring signature over scalars `K`, points `G`, oracle
outputs `R`, and public-key tags `Tg`. -/
public structure SaltedLRSSpec (K G R Tg : Type) where
  /-- Group generator; the public key of `sk` is `sk * g`. -/
  g : G
  /-- Decode an oracle output as a point (tag-point hash). -/
  toPt : R → G
  /-- Decode an oracle output as a scalar (ring-challenge hash). -/
  toSc : R → K
  /-- Encode a public key as a tag-point hash input. -/
  tagImg : G → Tg

/-- Random-oracle domain `Salt x (Tg + ((Fin n -> G) x G x M x G x G))`: tag-point inputs on the
left and ring-challenge inputs `(ring, I, m, L, R)` on the right. -/
public abbrev SaltedLRSDomain (Salt Tg M G : Type) (n : ℕ) : Type :=
  Salt × (Tg ⊕ ((Fin n → G) × G × M × G × G))

/-- Decidable equality on the oracle domain, assembled componentwise. -/
public instance instDecidableEqSaltedLRSDomain {Salt Tg M G : Type} {n : ℕ} [DecidableEq Salt]
    [DecidableEq Tg] [DecidableEq M] [DecidableEq G] :
    DecidableEq (SaltedLRSDomain Salt Tg M G n) :=
  instDecidableEqProd

/-- Finiteness of the oracle domain, assembled componentwise. -/
public instance instFintypeSaltedLRSDomain {Salt Tg M G : Type} {n : ℕ} [Fintype Salt]
    [Fintype Tg] [Fintype M] [Fintype G] :
    Fintype (SaltedLRSDomain Salt Tg M G n) :=
  instFintypeProd _ _

/-- Ring signature `(keyImage, c0, resp)` over a ring of size `n`. -/
@[ext] public structure SaltedLRSSig (K G : Type) (n : ℕ) where
  /-- Deterministic key image `sk * h(pk)` of the signer. -/
  keyImage : G
  /-- Challenge at ring position `0`. -/
  c0 : K
  /-- Responses at every ring position. -/
  resp : Fin n → K

section Pure

variable {Salt K G R Tg M : Type} {n : ℕ}

/-- Tag point `h(pk) = toPt (H (a, inl (tagImg pk)))`. -/
@[expose] public def saltedLrsTagPt (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (pk : G) : G :=
  spec.toPt (H (a, .inl (spec.tagImg pk)))

/-- Ring challenge `toSc (H (a, inr (ring, I, m, L, R)))`. -/
@[expose] public def saltedLrsChal (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (I : G) (m : M)
    (L Rt : G) : K :=
  spec.toSc (H (a, .inr (ring, I, m, L, Rt)))

/-- Two signatures (over rings of possibly different sizes) link when their key images agree. -/
@[expose] public def saltedLrsLink [DecidableEq G] {n' : ℕ} (σ : SaltedLRSSig K G n)
    (τ : SaltedLRSSig K G n') : Bool :=
  decide (σ.keyImage = τ.keyImage)

variable [Semiring K] [AddCommMonoid G] [Module K G]

/-- Deterministic key image `sk * h(sk * g)` of secret key `sk` under salt `a`. -/
@[expose] public def saltedLrsKeyImage (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (sk : K) : G :=
  sk • saltedLrsTagPt spec H a (sk • spec.g)

/-- One step `c -> Hs (s j * g + c * ring j, s j * h(ring j) + c * I)` of the challenge chain at
position `j`. -/
@[expose] public def saltedLrsStep (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (I : G) (m : M)
    (s : Fin n → K) (j : Fin n) (c : K) : K :=
  saltedLrsChal spec H a ring I m (s j • spec.g + c • ring j)
    (s j • saltedLrsTagPt spec H a (ring j) + c • I)

/-- A signature `sigma` is bound to the public key `pk` of its ring when `pk = x * g` and the key
image of `sigma` is `x * h(pk)` for some scalar `x` (the statement proved by the ring proof). -/
@[expose] public def SaltedLRSBinds
    (spec : SaltedLRSSpec K G R Tg) (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt)
    (ring : Fin n → G) (σ : SaltedLRSSig K G n) (pk : G) : Prop :=
  ∃ (j : Fin n) (x : K), ring j = pk ∧ pk = x • spec.g ∧
    σ.keyImage = x • saltedLrsTagPt spec H a pk

end Pure

/-! ### The Cyclic Challenge Walk -/

section Walk

variable {K : Type} {n : ℕ} [NeZero n]

/-- Walk `k` steps of the challenge chain from position `j` with challenge `c`. -/
@[expose] public def saltedLrsWalk (step : Fin n → K → K) : Fin n → K → ℕ → K
  | _, c, 0 => c
  | j, c, k + 1 => saltedLrsWalk step (j + 1) (step j c) k

/-- Walks compose: `k1 + k2` steps from `j` are `k2` steps from position `j + k1`. -/
public theorem saltedLrsWalk_add (step : Fin n → K → K) (k₂ : ℕ) :
    ∀ (k₁ : ℕ) (j : Fin n) (c : K), saltedLrsWalk step j c (k₁ + k₂) =
      saltedLrsWalk step (j + (k₁ : Fin n)) (saltedLrsWalk step j c k₁) k₂
  | 0, j, c => by simp [saltedLrsWalk]
  | k₁ + 1, j, c => by
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega]
    simp only [saltedLrsWalk]
    rw [saltedLrsWalk_add step k₂ k₁ (j + 1) (step j c)]
    congr 1
    push_cast
    ring

/-- Walks only depend on the steps at the positions they visit. -/
public theorem saltedLrsWalk_congr {step step' : Fin n → K → K} :
    ∀ (k : ℕ) (j : Fin n) (c : K), (∀ t < k, step' (j + (t : Fin n)) = step (j + (t : Fin n))) →
      saltedLrsWalk step' j c k = saltedLrsWalk step j c k
  | 0, _, _, _ => rfl
  | k + 1, j, c, h => by
    have h0 : step' j = step j := by simpa using h 0 (by omega)
    rw [saltedLrsWalk, saltedLrsWalk, h0]
    refine saltedLrsWalk_congr k (j + 1) (step j c) fun t ht => ?_
    have := h (t + 1) (by omega)
    rwa [Nat.cast_succ, ← add_assoc, add_right_comm] at this

/-- A chain closed after a full turn at position `j` is also closed at every later position. -/
public theorem saltedLrsWalk_rotate (step : Fin n → K → K) {j : Fin n} {c : K}
    (hclosed : saltedLrsWalk step j c n = c) (k : ℕ) :
    saltedLrsWalk step (j + (k : Fin n)) (saltedLrsWalk step j c k) n =
      saltedLrsWalk step j c k := by
  rw [← saltedLrsWalk_add, add_comm, saltedLrsWalk_add, Fin.natCast_self, add_zero, hclosed]

end Walk

/-! ### Verification, Signing, and Linking -/

section Scheme

variable {Salt K G R Tg M : Type} {n : ℕ} [NeZero n]

/-- Verify `sigma` on message `m` for ring `ring` under salt `a`: the challenge chain started at
position `0` with `sigma.c0` returns to `sigma.c0` after `n` steps. -/
@[expose] public def saltedLrsVerify [Semiring K] [AddCommMonoid G] [Module K G] [DecidableEq K]
    (spec : SaltedLRSSpec K G R Tg) (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt)
    (ring : Fin n → G) (m : M) (σ : SaltedLRSSig K G n) : Bool :=
  decide (saltedLrsWalk (saltedLrsStep spec H a ring σ.keyImage m σ.resp) 0 σ.c0 n = σ.c0)

variable [Ring K] [AddCommGroup G] [Module K G]

/-- Honest signing at position `pi` with secret key `sk`, nonce `u`, and filler responses `r`:
close the chain at `pi` with `s pi = u - c pi * sk`, then report the challenge at position `0`. -/
@[expose] public def saltedLrsSign (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk u : K) (r : Fin n → K) : SaltedLRSSig K G n :=
  let h := saltedLrsTagPt spec H a (ring π)
  let I := sk • h
  let c₁ := saltedLrsChal spec H a ring I m (u • spec.g) (u • h)
  let cπ := saltedLrsWalk (saltedLrsStep spec H a ring I m r) (π + 1) c₁ (n - 1)
  let s := Function.update r π (u - cπ * sk)
  ⟨I, saltedLrsWalk (saltedLrsStep spec H a ring I m s) (π + 1) c₁ (n - 1 - π.val), s⟩

private theorem natCast_succ_ne_zero {t : ℕ} (ht : t + 1 < n) :
    ((t + 1 : ℕ) : Fin n) ≠ 0 := by
  rw [Ne, Fin.natCast_eq_zero]
  exact Nat.not_dvd_of_pos_of_lt (by omega) ht

private theorem add_one_add_natCast_ne {π : Fin n} {t : ℕ} (ht : t < n - 1) :
    π + 1 + (t : Fin n) ≠ π := by
  intro h
  rw [add_assoc, add_eq_left] at h
  refine natCast_succ_ne_zero (n := n) (t := t) (by omega) ?_
  push_cast
  rwa [add_comm]

private theorem add_one_add_pred_eq (π : Fin n) : π + 1 + ((n - 1 : ℕ) : Fin n) = π := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [add_assoc, ← Nat.cast_one (R := Fin n), ← Nat.cast_add, Nat.add_sub_cancel' hn,
    Fin.natCast_self, add_zero]

private theorem add_one_add_rest_eq (π : Fin n) :
    π + 1 + ((n - 1 - π.val : ℕ) : Fin n) = 0 := by
  obtain ⟨p, hp⟩ := π
  dsimp only
  rw [show (⟨p, hp⟩ : Fin n) = ((p : ℕ) : Fin n) from (Fin.cast_val_eq_self _).symm,
    ← Nat.cast_one (R := Fin n), ← Nat.cast_add, ← Nat.cast_add,
    show p + 1 + (n - 1 - p) = n by omega, Fin.natCast_self]

omit [NeZero n] in
/-- The honest closing step at the signer position returns the first challenge. -/
private theorem saltedLrsStep_close (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    {sk : K} (hring : ring π = sk • spec.g) (u c : K) (r : Fin n → K) :
    saltedLrsStep spec H a ring (sk • saltedLrsTagPt spec H a (ring π)) m
        (Function.update r π (u - c * sk)) π c =
      saltedLrsChal spec H a ring (sk • saltedLrsTagPt spec H a (ring π)) m (u • spec.g)
        (u • saltedLrsTagPt spec H a (ring π)) := by
  simp only [saltedLrsStep, Function.update_self, hring, smul_smul, ← add_smul, sub_add_cancel]

/-- The honest chain is closed after a full turn from position `pi + 1`. -/
private theorem saltedLrsSign_closed (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    {sk : K} (hring : ring π = sk • spec.g) (u : K) (r : Fin n → K) :
    let h := saltedLrsTagPt spec H a (ring π)
    let c₁ := saltedLrsChal spec H a ring (sk • h) m (u • spec.g) (u • h)
    let cπ := saltedLrsWalk (saltedLrsStep spec H a ring (sk • h) m r) (π + 1) c₁ (n - 1)
    let step := saltedLrsStep spec H a ring (sk • h) m (Function.update r π (u - cπ * sk))
    saltedLrsWalk step (π + 1) c₁ n = c₁ := by
  intro h c₁ cπ step
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpre : saltedLrsWalk step (π + 1) c₁ (n - 1) = cπ :=
    saltedLrsWalk_congr (n - 1) (π + 1) c₁ fun t ht => funext fun c => by
      simp only [step, saltedLrsStep, Function.update_of_ne (add_one_add_natCast_ne ht)]
  calc saltedLrsWalk step (π + 1) c₁ n = saltedLrsWalk step (π + 1) c₁ (n - 1 + 1) := by
        rw [Nat.sub_add_cancel hn]
    _ = step π cπ := by
        rw [saltedLrsWalk_add step 1 (n - 1), hpre, add_one_add_pred_eq]
        rfl
    _ = c₁ := saltedLrsStep_close spec H a ring m π hring u cπ r

/-- **Verification correctness.** For every oracle `H`, salt `a`, message `m`, signer position `pi`
with `ring pi = sk * g`, nonce `u`, and filler responses `r`, the honest signature verifies. -/
public theorem saltedLrsVerify_sign [DecidableEq K] (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    {sk : K} (hring : ring π = sk • spec.g) (u : K) (r : Fin n → K) :
    saltedLrsVerify spec H a ring m (saltedLrsSign spec H a ring m π sk u r) = true := by
  have hrot := saltedLrsWalk_rotate _ (saltedLrsSign_closed spec H a ring m π hring u r)
    (n - 1 - π.val)
  rw [add_one_add_rest_eq] at hrot
  exact decide_eq_true hrot

/-- The key image of an honest signature is the signer's deterministic key image. -/
public theorem keyImage_saltedLrsSign (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    {sk : K} (hring : ring π = sk • spec.g) (u : K) (r : Fin n → K) :
    (saltedLrsSign spec H a ring m π sk u r).keyImage = saltedLrsKeyImage spec H a sk := by
  simp only [saltedLrsSign, saltedLrsKeyImage, saltedLrsTagPt, hring]

/-- **Linkability correctness.** Two honest signatures by the same secret key under the same salt
and oracle link, across arbitrary rings (of arbitrary sizes), messages, positions, nonces, and
filler responses. -/
public theorem saltedLrsLink_sign_sign [DecidableEq G] {n' : ℕ} [NeZero n']
    (spec : SaltedLRSSpec K G R Tg) (H : Salt × (Tg ⊕ ((Fin n → G) × G × M × G × G)) → R)
    (H' : Salt × (Tg ⊕ ((Fin n' → G) × G × M × G × G)) → R) (a : Salt)
    (hH : ∀ t : Tg, H (a, .inl t) = H' (a, .inl t))
    (ring : Fin n → G) (ring' : Fin n' → G) (m m' : M) (π : Fin n) (π' : Fin n') {sk : K}
    (hring : ring π = sk • spec.g) (hring' : ring' π' = sk • spec.g) (u u' : K)
    (r : Fin n → K) (r' : Fin n' → K) :
    saltedLrsLink (saltedLrsSign spec H a ring m π sk u r)
      (saltedLrsSign spec H' a ring' m' π' sk u' r') = true := by
  simp only [saltedLrsLink, decide_eq_true_eq, keyImage_saltedLrsSign spec H a ring m π hring,
    keyImage_saltedLrsSign spec H' a ring' m' π' hring', saltedLrsKeyImage, saltedLrsTagPt, hH]

/-- Honest signatures are bound to the signer's public key. -/
public theorem saltedLrsBinds_sign (spec : SaltedLRSSpec K G R Tg)
    (H : SaltedLRSDomain Salt Tg M G n → R) (a : Salt) (ring : Fin n → G) (m : M) (π : Fin n)
    {sk : K} (hring : ring π = sk • spec.g) (u : K) (r : Fin n → K) :
    SaltedLRSBinds spec H a ring (saltedLrsSign spec H a ring m π sk u r) (ring π) :=
  ⟨π, sk, rfl, hring, rfl⟩

end Scheme

/-! ### Deterministic Key-Image Uniqueness for `SaltedLRSBinds` -/

section Binding

variable {Salt K G R Tg M : Type} {n : ℕ}

variable [Ring K] [IsDomain K] [AddCommGroup G] [Module K G] [Module.IsTorsionFree K G]

/-- For a nonzero generator, the key image of every bound signature is determined by the bound
public key alone. -/
public theorem keyImage_eq_of_binds {spec : SaltedLRSSpec K G R Tg} (hg : spec.g ≠ 0)
    {H : SaltedLRSDomain Salt Tg M G n → R} {a : Salt} {ring : Fin n → G}
    {σ : SaltedLRSSig K G n} {pk : G} {x : K} (hx : pk = x • spec.g)
    (hσ : SaltedLRSBinds spec H a ring σ pk) :
    σ.keyImage = x • saltedLrsTagPt spec H a pk := by
  obtain ⟨_, y, _, hy, hI⟩ := hσ
  rw [hI, smul_left_injective K hg (hy.symm.trans hx)]

/-- **Key-image uniqueness for bound signatures.** A corollary of `smul_left_injective` on
`SaltedLRSBinds`: for a nonzero generator, any two signatures bound to the same public key `pk`
(over arbitrary rings of arbitrary sizes, and oracles agreeing on the tag-point hash at salt `a`)
have equal key images and therefore link. This does not inspect `saltedLrsVerify`;
verification-to-binding linkability soundness (extraction/forking) remains open. -/
public theorem saltedLrsLink_of_binds [DecidableEq G] {n' : ℕ} {spec : SaltedLRSSpec K G R Tg}
    (hg : spec.g ≠ 0) {H : SaltedLRSDomain Salt Tg M G n → R}
    {H' : SaltedLRSDomain Salt Tg M G n' → R} {a : Salt}
    (hH : ∀ t : Tg, H (a, .inl t) = H' (a, .inl t))
    {ring : Fin n → G} {ring' : Fin n' → G} {σ : SaltedLRSSig K G n}
    {τ : SaltedLRSSig K G n'} {pk : G} (hσ : SaltedLRSBinds spec H a ring σ pk)
    (hτ : SaltedLRSBinds spec H' a ring' τ pk) :
    saltedLrsLink σ τ = true := by
  obtain ⟨_, x, _, hx, hI⟩ := hσ
  rw [saltedLrsLink, decide_eq_true_eq, hI, keyImage_eq_of_binds hg hx hτ]
  simp only [saltedLrsTagPt, hH]

end Binding

end Cslib.Crypto.AIROM
