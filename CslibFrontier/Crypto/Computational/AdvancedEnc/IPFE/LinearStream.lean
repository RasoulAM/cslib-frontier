/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearZip
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualPairingAlgebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Core
import CslibFrontier.Tactic.EncLen

/-!
# Zero-Log Strictly Linear-Time Streaming Calculus (`IsLinStream`)

Provides a compositional calculus `IsLinStream encIn N M encOut f` asserting charged time and
workspace `O(|encIn x| + (N x + 1) * (M x + 1) ^ d)` strictly linear in `N x + 1` and polynomial
in `M x + 1`, with zero logarithmic overhead. Combinators cover linear projections, products,
list concatenation, small-parameter polynomial-time postprocessing, parameterized single-pass
`List.map`, unary zero-replication (`replicateZero`), `padZero`, and `zipFixed`.

Shared by linear-`msk` FH-IPFE and `(ABP, deg 2)` PHFE linear-time encryption.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.IsLinStream`: zero-log linear-in-`N`, poly-in-`M`
  `ComputableInOWithOutput` predicate.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.IsLinStream.of_linear`, `.const`, `.of_enc_eq`, `.prod`,
  `.append`, `.comp_polyParam`, `.streamMapWith`, `.replicateZero`, `.padZero`, `.zipFixed`:
  compositional zero-log linear-time streaming combinators.

## References

* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `82f797c42b0745a3122b11706dfd8b5156f184ed`), including
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/LinearZip.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/IPFE/DualPairingAlgebra.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/IPFE/LinearFH/Core.lean`,
  `PolyTimePow.lean`, and `StreamBatch.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Turing.MultiTapeTM

/-- Charged time and workspace `O(|in| + (N x + 1) * (M x + 1) ^ d)` for some exponent `d`,
strictly linear in `N x + 1` with zero logarithmic factor. -/
@[expose] def IsLinStream {α β : Type} (encIn : α ↪ List Bool) (N M : α → ℕ)
    (encOut : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ d, ComputableInOWithOutput f encIn encOut
    (fun x => (encIn x).length + (N x + 1) * (M x + 1) ^ d)
    (fun x => (encIn x).length + (N x + 1) * (M x + 1) ^ d)

/-- Helper bounding `(encList encA l).length` by `O((N + 1) * (M + 1) ^ e)`. -/
theorem encList_len_of_linBounds {β : Type} {encA : β ↪ List Bool}
    {l : List β} {N M cN c e : ℕ}
    (hl : l.length ≤ cN * (N + 1))
    (ha : ∀ a ∈ l, (encA a).length ≤ c * (M + 1) ^ e) :
    (encList encA l).length ≤ (2 * c + 1) * cN * ((N + 1) * (M + 1) ^ e) := by
  have h1 := length_encList_le encA l ha
  have h2 : 2 * (c * (M + 1) ^ e) + 1 ≤ (2 * c + 1) * (M + 1) ^ e := by
    have hp : 1 ≤ (M + 1) ^ e := Nat.one_le_pow e (M + 1) (Nat.add_pos_right M one_pos)
    nlinarith
  calc (encList encA l).length ≤ l.length * (2 * (c * (M + 1) ^ e) + 1) := h1
    _ ≤ (cN * (N + 1)) * ((2 * c + 1) * (M + 1) ^ e) := Nat.mul_le_mul hl h2
    _ = (2 * c + 1) * cN * ((N + 1) * (M + 1) ^ e) := by ring

/-- Arithmetic combination helper for streaming composition bounds. -/
theorem linStream_combine_bound {L N M dp e d A B K : ℕ}
    (hdp : dp ≤ d) (he : e ≤ d)
    (hA : A ≤ K * ((N + 1) * (M + 1) ^ e) + K * (M + 1) ^ e + K)
    (hB : B ≤ K * ((N + 1) * (M + 1) ^ d)) :
    L + (N + 1) * (M + 1) ^ dp + (A + B) ≤
      (3 * K + 2) * (L + (N + 1) * (M + 1) ^ d + 1) := by
  set X := (N + 1) * (M + 1) ^ d
  have hM : 0 < M + 1 := Nat.add_pos_right M one_pos
  have heLe : (M + 1) ^ e ≤ (M + 1) ^ d := Nat.pow_le_pow_right hM he
  have hdpLe : (M + 1) ^ dp ≤ (M + 1) ^ d := Nat.pow_le_pow_right hM hdp
  have h1 : (M + 1) ^ e ≤ X := heLe.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_right N one_pos))
  have h2 : (N + 1) * (M + 1) ^ e ≤ X := Nat.mul_le_mul_left _ heLe
  have h3 : (N + 1) * (M + 1) ^ dp ≤ X := Nat.mul_le_mul_left _ hdpLe
  have hK1 : K * (M + 1) ^ e ≤ K * X := Nat.mul_le_mul_left K h1
  have hK2 : K * ((N + 1) * (M + 1) ^ e) ≤ K * X := Nat.mul_le_mul_left K h2
  have hL : L ≤ (3 * K + 2) * L := Nat.le_mul_of_pos_left L (by omega)
  have hexp : (3 * K + 2) * (L + X + 1) = (3 * K + 2) * L + 3 * (K * X) + 2 * X + 3 * K + 2 := by
    ring
  omega

/-- Arithmetic helper bounding `(L + 1) * A ^ dm ≤ K * ((N + 1) * (M + 1) ^ d)`. -/
theorem linStream_termB_bound {L N M cN A C e dm d K : ℕ}
    (hL : L ≤ cN * (N + 1)) (hA : A ≤ C * (M + 1) ^ e)
    (hed : e * dm ≤ d) (hK : (cN + 1) * C ^ dm ≤ K) :
    (L + 1) * A ^ dm ≤ K * ((N + 1) * (M + 1) ^ d) := by
  have hpow : A ^ dm ≤ C ^ dm * (M + 1) ^ d := by
    calc A ^ dm ≤ (C * (M + 1) ^ e) ^ dm := Nat.pow_le_pow_left hA dm
      _ = C ^ dm * (M + 1) ^ (e * dm) := by rw [Nat.mul_pow, pow_mul]
      _ ≤ C ^ dm * (M + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.add_pos_right M one_pos) hed)
  calc (L + 1) * A ^ dm ≤ ((cN + 1) * (N + 1)) * (C ^ dm * (M + 1) ^ d) :=
        Nat.mul_le_mul (by nlinarith) hpow
    _ = ((cN + 1) * C ^ dm) * ((N + 1) * (M + 1) ^ d) := by ring
    _ ≤ K * ((N + 1) * (M + 1) ^ d) := Nat.mul_le_mul_right _ hK

/-- Arithmetic helper bounding `L + (N + 1) * (M + 1) ^ dp + A ≤ (C + 2) * (L + X + 1)`. -/
theorem linStream_add_mul_bound {L N M dp d A C : ℕ}
    (hdp : dp ≤ d) (hA : A ≤ C * ((N + 1) * (M + 1) ^ d)) :
    L + (N + 1) * (M + 1) ^ dp + A ≤ (C + 2) * (L + (N + 1) * (M + 1) ^ d + 1) := by
  set X := (N + 1) * (M + 1) ^ d
  have h3 : (N + 1) * (M + 1) ^ dp ≤ X :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.add_pos_right M one_pos) hdp)
  have hL : L ≤ (C + 2) * L := Nat.le_mul_of_pos_left L (Nat.add_pos_right C (by omega))
  have hexp : (C + 2) * (L + X + 1) = (C + 2) * L + C * X + 2 * X + C + 2 := by ring
  calc L + (N + 1) * (M + 1) ^ dp + A ≤ (C + 2) * L + X + C * X :=
        Nat.add_le_add (Nat.add_le_add hL h3) hA
    _ ≤ (C + 2) * (L + X + 1) := by
      rw [hexp]
      omega

private theorem linStream_scale_elem {β : Type} {encA : β ↪ List Bool}
    {l : List β} {M ca ea e : ℕ} (he : ea ≤ e)
    (hca : ∀ a ∈ l, (encA a).length ≤ ca * (M + 1) ^ ea) :
    ∀ a ∈ l, (encA a).length ≤ ca * (M + 1) ^ e := fun a ha =>
  (hca a ha).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.add_pos_right M one_pos) he))

private theorem linStream_scale_val {M c e₁ e₂ v : ℕ} (he : e₁ ≤ e₂)
    (hv : v ≤ c * (M + 1) ^ e₁) : v ≤ c * (M + 1) ^ e₂ :=
  hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.add_pos_right M one_pos) he))

private theorem linStream_max_add_le {L N M d₁ d₂ : ℕ} :
    (L + (N + 1) * (M + 1) ^ d₁) + (L + (N + 1) * (M + 1) ^ d₂) ≤
      2 * (L + (N + 1) * (M + 1) ^ max d₁ d₂ + 1) := by
  have ha := Nat.mul_le_mul_left (N + 1)
    (Nat.pow_le_pow_right (Nat.add_pos_right M one_pos) (le_max_left d₁ d₂))
  have hb := Nat.mul_le_mul_left (N + 1)
    (Nat.pow_le_pow_right (Nat.add_pos_right M one_pos) (le_max_right d₁ d₂))
  omega

namespace IsLinStream

variable {α β γ : Type} {encIn : α ↪ List Bool} {N M : α → ℕ}

/-- Any linear-time map `O(|in|)` belongs to `IsLinStream`. -/
theorem of_linear {encOut : β ↪ List Bool} {f : α → β}
    (hf : ComputableInOWithOutput f encIn encOut
      (fun x => (encIn x).length) (fun x => (encIn x).length)) :
    IsLinStream encIn N M encOut f :=
  ⟨0, hf.mono 1 (fun _ => by omega) (fun _ => by omega)⟩

/-- Any constant output belongs to `IsLinStream`. -/
theorem const {encOut : β ↪ List Bool} (v : β) :
    IsLinStream encIn N M encOut (fun _ => v) :=
  ⟨0, (ComputableInOWithOutput.constZero v).mono 1 (fun _ => by omega) (fun _ => by omega)⟩

/-- Transport `IsLinStream` across encoding-preserving equality. -/
theorem of_enc_eq {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : IsLinStream encIn N M encB f) (heq : ∀ x, encC (g x) = encB (f x)) :
    IsLinStream encIn N M encC g := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, hd.of_enc_eq heq⟩

/-- Enlarging `(N, M)` preserves `IsLinStream`. -/
theorem mono {encOut : β ↪ List Bool} {N' M' : α → ℕ} {f : α → β}
    (hf : IsLinStream encIn N M encOut f) (hN : ∀ x, N x ≤ N' x) (hM : ∀ x, M x ≤ M' x) :
    IsLinStream encIn N' M' encOut f := by
  obtain ⟨d, hd⟩ := hf
  have hle (x : α) : (encIn x).length + (N x + 1) * (M x + 1) ^ d ≤
      1 * ((encIn x).length + (N' x + 1) * (M' x + 1) ^ d + 1) := by
    have h1 := Nat.mul_le_mul (Nat.add_le_add_right (hN x) 1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hM x) 1) d)
    omega
  exact ⟨d, hd.mono 1 hle hle⟩

/-- Pairing two `IsLinStream` computations stays in `IsLinStream`. -/
theorem prod {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : IsLinStream encIn N M encB f) (hg : IsLinStream encIn N M encC g) :
    IsLinStream encIn N M (encProd encB encC) (fun x => (f x, g x)) := by
  obtain ⟨d₁, h₁⟩ := hf
  obtain ⟨d₂, h₂⟩ := hg
  exact ⟨max d₁ d₂,
    (h₁.prod h₂).mono 2 (fun _ => linStream_max_add_le) (fun _ => linStream_max_add_le)⟩

/-- Concatenating two `IsLinStream` lists stays in `IsLinStream`. -/
theorem append {encA : β ↪ List Bool} {f g : α → List β}
    (hf : IsLinStream encIn N M (encList encA) f)
    (hg : IsLinStream encIn N M (encList encA) g) :
    IsLinStream encIn N M (encList encA) (fun x => f x ++ g x) := by
  obtain ⟨d₁, h₁⟩ := hf
  obtain ⟨d₂, h₂⟩ := hg
  exact ⟨max d₁ d₂, (h₁.append h₂ fun _ => encList_append _ _ _).mono 2
    (fun _ => linStream_max_add_le) (fun _ => linStream_max_add_le)⟩

/-- Composing a polynomial-time map `f` onto a small-output (`≤ poly(M x)`) `IsLinStream` argument
stays in `IsLinStream`. -/
theorem comp_polyParam {encA : β ↪ List Bool} {encB : γ ↪ List Bool}
    {g : α → β} {f : β → γ} (hg : IsLinStream encIn N M encA g)
    (hf : ComputableInPolyTime f encA encB)
    (hM : ∃ c e, ∀ x, (encA (g x)).length ≤ c * (M x + 1) ^ e) :
    IsLinStream encIn N M encB (fun x => f (g x)) := by
  obtain ⟨dg, hgd⟩ := hg
  obtain ⟨df, hfd⟩ := hf.exists_computableInO_pow
  obtain ⟨c, e, hc⟩ := hM
  let d := max dg (e * df)
  have hbd (x : α) :
      ((encIn x).length + (N x + 1) * (M x + 1) ^ dg) + ((encA (g x)).length + 1) ^ df ≤
      ((c + 1) ^ df + 2) * ((encIn x).length + (N x + 1) * (M x + 1) ^ d + 1) := by
    have h1 : (encA (g x)).length + 1 ≤ (c + 1) * (M x + 1) ^ e := by
      have hp : 1 ≤ (M x + 1) ^ e := Nat.one_le_pow _ _ (Nat.add_pos_right _ one_pos)
      have := hc x
      nlinarith
    have h2 : ((encA (g x)).length + 1) ^ df ≤ (c + 1) ^ df * ((N x + 1) * (M x + 1) ^ d) := by
      calc ((encA (g x)).length + 1) ^ df ≤ ((c + 1) * (M x + 1) ^ e) ^ df :=
            Nat.pow_le_pow_left h1 df
        _ = (c + 1) ^ df * (M x + 1) ^ (e * df) := by rw [Nat.mul_pow, pow_mul]
        _ ≤ (c + 1) ^ df * (M x + 1) ^ d :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.add_pos_right _ one_pos) (le_max_right _ _))
        _ ≤ (c + 1) ^ df * ((N x + 1) * (M x + 1) ^ d) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ one_pos))
    exact linStream_add_mul_bound (le_max_left _ _) h2
  exact ⟨d, (hfd.comp hgd).mono ((c + 1) ^ df + 2) hbd hbd⟩

/-- Parameterized single-pass streaming `List.map` stays in `IsLinStream`. -/
theorem streamMapWith {σ : Type} {encS : σ ↪ List Bool} {encA : β ↪ List Bool}
    {encB : γ ↪ List Bool} {s : α → σ} {l : α → List β} {f : σ × β → γ}
    (hs : IsLinStream encIn N M encS s) (hl : IsLinStream encIn N M (encList encA) l)
    (hf : ComputableInPolyTime f (encProd encS encA) encB)
    (hsLen : ∃ c e, ∀ x, (encS (s x)).length ≤ c * (M x + 1) ^ e)
    (hlLen : ∃ cN, ∀ x, (l x).length ≤ cN * (N x + 1))
    (haLen : ∃ c e, ∀ x, ∀ a ∈ l x, (encA a).length ≤ c * (M x + 1) ^ e) :
    IsLinStream encIn N M (encList encB) (fun x => (l x).map fun a => f (s x, a)) := by
  obtain ⟨dp, hpair⟩ := hs.prod hl
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith f hf
  obtain ⟨cs, es, hcs⟩ := hsLen
  obtain ⟨cN, hcN⟩ := hlLen
  obtain ⟨ca, ea, hca⟩ := haLen
  let e := max es ea
  let d := max dp (max e (e * dm))
  let K := max (2 * cs + 1) (max ((2 * ca + 1) * cN) ((cN + 1) * (cs + ca + 1) ^ dm)) + 1
  have hbd (x : α) :
      ((encIn x).length + (N x + 1) * (M x + 1) ^ dp) +
        ((encProd encS (encList encA) (s x, l x)).length +
          ((l x).length + 1) *
            ((encS (s x)).length + listMax (fun a => (encA a).length) (l x) + 1) ^ dm) ≤
      (3 * K + 2) * ((encIn x).length + (N x + 1) * (M x + 1) ^ d + 1) := by
    have hMe : 1 ≤ (M x + 1) ^ e := Nat.one_le_pow _ _ (Nat.add_pos_right _ one_pos)
    have hs1 := linStream_scale_val (le_max_left es ea) (hcs x)
    have hlEnc :=
      encList_len_of_linBounds (hcN x) (linStream_scale_elem (le_max_right es ea) (hca x))
    have hml := listMax_le (linStream_scale_elem (le_max_right es ea) (hca x))
    have hA : (encProd encS (encList encA) (s x, l x)).length ≤
        K * ((N x + 1) * (M x + 1) ^ e) + K * (M x + 1) ^ e + K := by
      have hlen := length_encProd encS (encList encA) (s x, l x)
      have hK1 : 2 * cs ≤ K := by
        dsimp only [K]
        omega
      have hK2 : (2 * ca + 1) * cN ≤ K := by
        dsimp only [K]
        omega
      have hK3 : 1 ≤ K := by
        dsimp only [K]
        omega
      have := Nat.mul_le_mul_right ((M x + 1) ^ e) hK1
      have := Nat.mul_le_mul_right ((N x + 1) * (M x + 1) ^ e) hK2
      dsimp only at hlen
      nlinarith
    have hK4 : (cN + 1) * (cs + ca + 1) ^ dm ≤ K := by
      dsimp only [K]
      omega
    have hB := linStream_termB_bound (hcN x) (by nlinarith :
        (encS (s x)).length + listMax (fun a => (encA a).length) (l x) + 1 ≤
          (cs + ca + 1) * (M x + 1) ^ e)
      ((le_max_right e _).trans (le_max_right dp _)) hK4
    exact linStream_combine_bound (le_max_left _ _) ((le_max_left e _).trans (le_max_right dp _))
      hA hB
  exact ⟨d, (hm.comp hpair).mono (3 * K + 2) hbd hbd⟩

/-- Unary zero-replication `k ↦ List.replicate k 0` stays in `IsLinStream`. -/
theorem replicateZero {k : α → ℕ} (hk : IsLinStream encIn N M encUnary k) :
    IsLinStream encIn N M (encList encNat) (fun x => List.replicate (k x) 0) := by
  obtain ⟨d, hd⟩ := hk
  exact ⟨d,
    (ComputableInDegree.replicate_of_enc_nil (encA := encNat) (a := 0) rfl).inO_one.comp_linear
      hd⟩

/-- Zero-padding/truncation `padZero` stays in `IsLinStream`. -/
theorem padZero {ℓ : α → ℕ} {v : α → List ℕ}
    (hℓ : IsLinStream encIn N M encUnary ℓ)
    (hv : IsLinStream encIn N M (encList encNat) v) :
    IsLinStream encIn N M (encList encNat) (fun x => IPFE.padZero (ℓ x) (v x)) := by
  obtain ⟨d, hd⟩ := hℓ.prod hv
  exact ⟨d, computableInDegree_padZero.inO_one.comp_linear hd⟩

/-- Fixed-width list zipping `zipFixed` stays in `IsLinStream`. -/
theorem zipFixed {encA : β ↪ List Bool} {encB : γ ↪ List Bool}
    {decA : List Bool → β} {decB : List Bool → γ}
    {W : α → ℕ} {xs : α → List β} {ys : α → List γ}
    (hW : IsLinStream encIn N M encUnary W)
    (hxs : IsLinStream encIn N M (encList encA) xs)
    (hys : IsLinStream encIn N M (encList encB) ys)
    (hdecA : ComputableInPolyTime decA encBits encA)
    (hdecB : ComputableInPolyTime decB encBits encB)
    (hWLen : ∃ c e, ∀ x, W x ≤ c * (M x + 1) ^ e)
    (hxsLen : ∃ cN, ∀ x, (xs x).length ≤ cN * (N x + 1))
    (hysLen : ∃ cN, ∀ x, (ys x).length ≤ cN * (N x + 1))
    (haLen : ∃ c e, ∀ x, ∀ a ∈ xs x, (encA a).length ≤ c * (M x + 1) ^ e)
    (hbLen : ∃ c e, ∀ x, ∀ b ∈ ys x, (encB b).length ≤ c * (M x + 1) ^ e) :
    IsLinStream encIn N M (encList (encProd encA encB))
      (fun x => Turing.MultiTapeTM.zipFixed encA encB decA decB (W x) (xs x) (ys x)) := by
  obtain ⟨dp, hp⟩ := hW.prod (hxs.prod hys)
  obtain ⟨dz, hz⟩ := computableInOWithOutput_zipFixed hdecA hdecB
  obtain ⟨cW, eW, hcW⟩ := hWLen
  obtain ⟨cx, hcx⟩ := hxsLen
  obtain ⟨cy, hcy⟩ := hysLen
  obtain ⟨ca, ea, hca⟩ := haLen
  obtain ⟨cb, eb, hcb⟩ := hbLen
  let e := max eW (max ea eb)
  let d := max dp (max e (e * dz))
  let K := max (2 * cW + 2) (max (2 * (2 * ca + 1) * cx + (2 * cb + 1) * cy)
    ((cx + cy + 1) * (cW + ca + cb + 1) ^ dz)) + 1
  have hbd (x : α) :
      ((encIn x).length + (N x + 1) * (M x + 1) ^ dp) +
        ((encProd encUnary (encProd (encList encA) (encList encB)) (W x, (xs x, ys x))).length +
          ((xs x).length + (ys x).length + 1) *
            (W x + listMax (fun a => (encA a).length) (xs x) +
              listMax (fun b => (encB b).length) (ys x) + 1) ^ dz) ≤
      (3 * K + 2) * ((encIn x).length + (N x + 1) * (M x + 1) ^ d + 1) := by
    have hMe : 1 ≤ (M x + 1) ^ e := Nat.one_le_pow _ _ (Nat.add_pos_right _ one_pos)
    have hW1 := linStream_scale_val (le_max_left eW (max ea eb)) (hcW x)
    have ha1 := linStream_scale_elem ((le_max_left ea eb).trans (le_max_right eW _)) (hca x)
    have hb1 := linStream_scale_elem ((le_max_right ea eb).trans (le_max_right eW _)) (hcb x)
    have hmlA := listMax_le ha1
    have hmlB := listMax_le hb1
    have hxsEnc := encList_len_of_linBounds (hcx x) ha1
    have hysEnc := encList_len_of_linBounds (hcy x) hb1
    have hA : (encProd encUnary (encProd (encList encA) (encList encB))
        (W x, (xs x, ys x))).length ≤
        K * ((N x + 1) * (M x + 1) ^ e) + K * (M x + 1) ^ e + K := by
      have hlen : (encProd encUnary (encProd (encList encA) (encList encB))
          (W x, (xs x, ys x))).length =
          2 * W x + 2 * (encList encA (xs x)).length +
            (encList encB (ys x)).length + 2 := by enc_len
      have hK1 : 2 * cW ≤ K := by
        dsimp only [K]
        omega
      have hK2 : 2 * (2 * ca + 1) * cx + (2 * cb + 1) * cy ≤ K := by
        dsimp only [K]
        omega
      have hK3 : 2 ≤ K := by
        dsimp only [K]
        omega
      have := Nat.mul_le_mul_right ((M x + 1) ^ e) hK1
      have := Nat.mul_le_mul_right ((N x + 1) * (M x + 1) ^ e) hK2
      nlinarith
    have hxy : (xs x).length + (ys x).length ≤ (cx + cy) * (N x + 1) := by
      have := hcx x
      have := hcy x
      nlinarith
    have hK4 : (cx + cy + 1) * (cW + ca + cb + 1) ^ dz ≤ K := by
      dsimp only [K]
      omega
    have hB := linStream_termB_bound hxy
      (by nlinarith : W x + listMax (fun a => (encA a).length) (xs x) +
        listMax (fun b => (encB b).length) (ys x) + 1 ≤ (cW + ca + cb + 1) * (M x + 1) ^ e)
      ((le_max_right e _).trans (le_max_right dp _)) hK4
    exact linStream_combine_bound (le_max_left _ _) ((le_max_left e _).trans (le_max_right dp _))
      hA hB
  exact ⟨d, (hz.comp hp).mono (3 * K + 2) hbd hbd⟩

end IsLinStream

end Cslib.Crypto.AdvancedEnc.IPFE
