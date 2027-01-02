/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Time.MapMLinear
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Succinct.GKP13.Construction

/-!
# Linear-in-Output Succinct Encryption Runtime for GKP+13 (`ComputesInTimeOn`)

Proves an explicit halting `ComputesInTimeOn` runtime bound for `GKP13.enc` that is **strictly
linear (degree 1) in `outLen`** and **strictly independent of circuit size `S`**:
`c * ((e a).length + 1) ^ d * ((inp a).params.outLen + 1)` on the compact-plus-unary input encoding
`encWithUnary e (fun a => (inp a).params.outLen)`.

This stronger degree-1 runtime certificate (beyond plain polynomial time in `outLen`) is required
for downstream sublinear-efficiency FE bootstrapping (`LPST16` / `JLS21` Section 5), where setting
`outLen <= S^(1 - sigma)` must yield encryption time `poly(lambda, l, D, log S) * S^(1 - sigma)`.

The proof instantiates the generic two-stage linear-in-count traversal
`Cslib.Probability.computesInTimeOn_bind_mapM_range_linear` with `encBase` and `encOneOutput` and
projects the resulting `((skFhe, fheCts), outputCts)` pair to `GKP13Ct.mk fheCts outputCts` in
linear time.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.GKP13.EncInput.encLinear`: succinct linear-in-`outLen` framing
  encoding pairing `EncInput.encCompact` with unary `inp.params.outLen` (with `@[simp, scoped
  grind =]` length equation `EncInput.length_encLinear`).

## Main results

* `Cslib.Crypto.Obfuscation.FE.GKP13.computesInTimeOn_enc_succinct`: general compact-input
  `ComputesInTimeOn` bound `c * ((e a).length + 1) ^ d * ((inp a).params.outLen + 1)`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.computesInTimeOn_enc_linear`: specialization to
  `EncInput.encLinear`.

## References

* S. Goldwasser, Y. Kalai, R. A. Popa, V. Vaikuntanathan, and N. Zeldovich, *Reusable Garbled
  Circuits and Succinct Functional Encryption*, STOC 2013 (ePrint 2012/733; bibliographic
  background; exact section/lemma locators are not audited here).
* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, `origin/main` commit `d8e1b9646722c695b0553cf994ee4f2d92a22c52`):
  `CslibFrontier/Crypto/Computational/Obfuscation/FE/Succinct/GKP13/Construction.lean`
  (Samuel Schlesinger), alongside
  `CslibFrontier/Computability/Probabilistic/Time/MapMLinear.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.GKP13

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped EncInput

/-- Succinct linear-in-`outLen` framing encoding of `EncInput`: `encCompact` paired with
`encUnary inp.params.outLen`, of total length
`2 * (EncInput.encCompact inp).length + 1 + inp.params.outLen`. -/
@[expose] def EncInput.encLinear : EncInput ↪ List Bool :=
  encWithUnary EncInput.encCompact (fun inp => inp.params.outLen)

/-- Exact encoded bit length of `EncInput.encLinear inp`. -/
@[simp, scoped grind =]
theorem EncInput.length_encLinear (inp : EncInput) :
    (EncInput.encLinear inp).length =
      2 * (EncInput.encCompact inp).length + 1 + inp.params.outLen := by
  simp [EncInput.encLinear]

/-- **Succinct linear-in-`outLen` encryption runtime**: for any compact input family `inp` (where
`outLen` is encoded in binary inside `e`) and strict-PPT noise samplers, `GKP13.enc` on the
paired input `encWithUnary e (fun a => (inp a).params.outLen)` has an explicit halting
`ComputesInTimeOn` realization running in time
`c * ((e a).length + 1) ^ d * ((inp a).params.outLen + 1)`, strictly degree 1 in `outLen` and
strictly independent of circuit size `S`. -/
theorem computesInTimeOn_enc_succinct {α : Type} {e : α ↪ List Bool}
    (prg : PRG.NC0PRGFamily) {inp : α → EncInput}
    (hinp : ComputableInPolyTime inp e EncInput.encCompact)
    {abeNoise : (a : α) → ProbComp (ZMod (inp a).params.abe.modulus)}
    (habe : IsPPTOn e encNat (fun a => ZMod.val <$> abeNoise a))
    {fheNoise : (a : α) → ProbComp (ZMod (inp a).params.fheP)}
    (hfhe : IsPPTOn e encNat (fun a => ZMod.val <$> fheNoise a)) :
    ∃ c d : ℕ, ComputesInTimeOn (encWithUnary e (fun a => (inp a).params.outLen)) GKP13Ct.enc
      (fun a => c * ((e a).length + 1) ^ d * ((inp a).params.outLen + 1))
      (fun a => enc (inp a).params (abeNoise a) (fheNoise a) prg (inp a).mpk (inp a).msg) := by
  let encB := encProd encBits (encList encBits)
  have hstep : IsPPTOn (encProd (encProd e encB) encNat) GKP13OutputCt.enc
      (fun q => encOneOutput (inp q.1.1).params (abeNoise q.1.1) prg (inp q.1.1).mpk
        q.1.2.1 q.1.2.2 q.2) :=
    (isPPTOn_encOneOutput_compact prg hinp habe).preprocess
      ((ComputableInPolyTime.of_eq (encIn := encProd e encB) (encOut := encShared e)
        (f := fun p => EncShared.mk p.1 p.2.1 p.2.2) fun _ => rfl).comp
        (fst (encProd e encB) encNat) |>.prod (snd (encProd e encB) encNat))
  obtain ⟨c1, d1, hmain⟩ := computesInTimeOn_bind_mapM_range_linear
    (step := fun a b o => encOneOutput (inp a).params (abeNoise a) prg (inp a).mpk b.1 b.2 o)
    ((GKP13Params.encCompact_outLen_polyTime
        (EncInput.encCompact_params_polyTime hinp)).polyBounded_length.mono fun a => by
      rw [encNat_apply, Nat.size_eq_bits_len])
    (isPPTOn_encBase_compact hinp hfhe) hstep
  obtain ⟨ca, hproj⟩ := (((((ComputableInOWithOutput.snd encBits (encList encBits)).comp_linear
      (ComputableInOWithOutput.fst encB (encList GKP13OutputCt.enc))).prod
    (ComputableInOWithOutput.snd encB (encList GKP13OutputCt.enc))).mono
    (T' := fun p => (encProd encB (encList GKP13OutputCt.enc) p).length)
    (S' := fun p => (encProd encB (encList GKP13OutputCt.enc) p).length) 2
    (fun _ => by omega) (fun _ => by omega)).of_enc_eq (encC := GKP13Ct.enc)
    (g := fun p : (List Bool × List (List Bool)) × List GKP13OutputCt =>
      GKP13Ct.mk p.1.2 p.2) fun _ => rfl).computableInO
  have hmapped := hmain.map hproj
    (tf' := fun a => ca * (c1 * ((e a).length + 1) ^ d1 * ((inp a).params.outLen + 1) + 1))
    fun a p hp => Nat.mul_le_mul_left ca (Nat.add_le_add_right (hmain.length_le a hp) 1)
  refine ⟨(2 + ca) * c1 + ca + 4, d1, (hmapped.mono fun a => ?_).congr fun a => ?_⟩
  · have hM : 1 ≤ ((e a).length + 1) ^ d1 * ((inp a).params.outLen + 1) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.succ_pos _)
    nlinarith
  · simp only [enc, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

/-- Specialization of `computesInTimeOn_enc_succinct` directly to `EncInput.encLinear`:
`GKP13.enc` runs in explicit halting time
`c * ((EncInput.encCompact inp).length + 1) ^ d * (inp.params.outLen + 1)`. -/
theorem computesInTimeOn_enc_linear (prg : PRG.NC0PRGFamily)
    {abeNoise : (inp : EncInput) → ProbComp (ZMod inp.params.abe.modulus)}
    (habe : IsPPTOn EncInput.encCompact encNat (fun inp => ZMod.val <$> abeNoise inp))
    {fheNoise : (inp : EncInput) → ProbComp (ZMod inp.params.fheP)}
    (hfhe : IsPPTOn EncInput.encCompact encNat (fun inp => ZMod.val <$> fheNoise inp)) :
    ∃ c d : ℕ, ComputesInTimeOn EncInput.encLinear GKP13Ct.enc
      (fun inp => c * ((EncInput.encCompact inp).length + 1) ^ d * (inp.params.outLen + 1))
      (fun inp => enc inp.params (abeNoise inp) (fheNoise inp) prg inp.mpk inp.msg) :=
  computesInTimeOn_enc_succinct prg id' habe hfhe

private example (prg : PRG.NC0PRGFamily) :
    ∃ c d : ℕ, ComputesInTimeOn EncInput.encLinear GKP13Ct.enc
      (fun inp => c * ((EncInput.encCompact inp).length + 1) ^ d * (inp.params.outLen + 1))
      (fun inp => enc inp.params (pure 0) (pure 0) prg inp.mpk inp.msg) :=
  computesInTimeOn_enc_linear prg
    ((const 0).isPPTOn.congr fun _ => by simp)
    ((const 0).isPPTOn.congr fun _ => by simp)

end Cslib.Crypto.Obfuscation.FE.GKP13
