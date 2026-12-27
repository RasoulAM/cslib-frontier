/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali
public import CslibFrontier.Foundations.Data.BitString.Block

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.RealizePPT

/-!
# Growing Goldwasser–Micali Matrix cPIR Families (Step Toward Kushilevitz–Ostrovsky 1997)

Growing-database 2D matrix single-server computational Private Information Retrieval (cPIR) family
over Goldwasser–Micali encryption, as a step toward [KushilevitzOstrovsky1997] Section 3.1
(tracked under #12909; see also [KatzLindell2020], Section 15.4.4; not a verified/registered
`CslibFrontierResults/` endpoint). At security parameter `n`, the database is a flat bit string of
`N n = s n ^ 2` bits, viewed as an `s n × s n` row-major matrix via `Cslib.BitString.block`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily`: the growing flat-database family
  built from `gmMatrixCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixEncodeWord`: the polynomial-time plaintext
  encoder (one-hot column selector of the encoded flat index).
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixAnswerWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixReconstructWord`: word-level server answer and
  client reconstruction algorithms.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixFamily_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmMatrixFamily_textbook`: correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixFamily_textbook`:
  adaptive chosen-index privacy over the growing index types `Fin (s n ^ 2)` from
  `QuadraticResiduosityHard` without any prime-size bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixFamily_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_le_sqrt_mul`: `O(√(N n) · K n)`
  communication, strictly below `N n` once `8 * K n + 4 ≤ s n` (`gmMatrixWireBound_lt_sq`).
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_query_gmMatrixFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_answer_gmMatrixFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_reconstruct_gmMatrixFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.isEfficient_gmMatrixFamily`: honest-party efficiency
  (strict-PPT query generation, polynomial-time answer and reconstruction).
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily_blum_secure_sublinear_efficient`:
  simultaneous correctness, privacy, sublinear communication, and honest-party efficiency step.

## Scope and modeling boundaries

* **Modulus generator & QR assumption (#5293 §3, #5578)**: Correctness, privacy, and efficiency
  theorems are parameterized by a caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc`
  (native prime-pair generation remains open under #5293 §3) under `QuadraticResiduosityHard`
  (whose `[KatzLindell2020]` locator remains unverified under #5578).
* **Uniform privacy model**: `SingleServerCPIRFamily.IsChosenIndexPrivate` quantifies over uniform
  strict-PPT two-stage adversaries against the explicit binary index encoding `encFinNat`, rather
  than [KushilevitzOstrovsky1997]'s non-uniform circuit privacy model.
* **Source locators**: Full proceedings text of [KushilevitzOstrovsky1997] was not locally
  inspected (`manual/sources.md#kushilevitzostrovsky1997`); exact internal theorem numbers are not
  claimed verbatim.

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Section 3.1 (exact internal theorem numbering not verified against proceedings PDF).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- **Growing Goldwasser–Micali matrix cPIR family**: at security parameter `n`, the database is a
flat bit string `Fin (s n ^ 2) → Bool`, viewed as an `s n × s n` matrix in row-major order and
served by `gmMatrixCPIR keyGen (s n) (s n)`. -/
@[expose] noncomputable def gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) : SingleServerCPIRFamily (fun n => Fin (s n ^ 2)) :=
  SingleServerCPIRFamily.ofSeq fun n =>
    (gmMatrixCPIR keyGen (s n) (s n)).comap
      (fun i => finProdFinEquiv.symm (i.cast (sq (s n))))
      (fun x p => BitString.block (x ∘ Fin.cast (sq (s n)).symm) p.1 p.2) id

/-- Plaintext encoder of `gmMatrixFamily`: the one-hot column selector `oneHotNat (s n) (j % s n)`
of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixEncodeWord (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  oneHotNat (s n) (ofBits w % s n)

private theorem computableInPolyTime_gmMatrixEncodeWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => gmMatrixEncodeWord s p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [gmMatrixEncodeWord]

/-- The server query of `gmMatrixFamily` is the public-key ciphertext query on the encoded flat
index. -/
theorem eval_serverQuery_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) :
    ProbComp.eval ((gmMatrixFamily keyGen s).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (gmMatrixEncodeWord s n (encFinNat (s n ^ 2) i))) := by
  rw [gmMatrixFamily, SingleServerCPIRFamily.serverQuery_ofSeq, SingleServerCPIR.serverQuery_comap,
    eval_serverQuery_gmMatrixCPIR]
  simp only [gmMatrixEncodeWord, encFinNat_apply, ofBits_encNat, oneHotBits_eq_oneHotNat,
    finProdFinEquiv_symm_apply, Fin.modNat, Fin.val_cast]

/-! ### Correctness -/

private theorem proj_matrix_embed (s : ℕ) (x : Fin (s ^ 2) → Bool) (i : Fin (s ^ 2)) :
    id (BitString.block (x ∘ Fin.cast (sq s).symm)
      (finProdFinEquiv.symm (i.cast (sq s))).1
      (finProdFinEquiv.symm (i.cast (sq s))).2) = x i := by
  simp only [BitString.block, Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply,
    Fin.cast_cast, Fin.cast_refl, id_eq]

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixFamily_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (s : ℕ → ℕ) : (gmMatrixFamily (GoldwasserMicali.keyGen gen) s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmMatrixCPIR_keyGen gen (s n) (s n)).comap (proj_matrix_embed (s n))

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmMatrixCPIR_blum hblum (s n) (s n)).comap (proj_matrix_embed (s n))

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixFamily` under
`GoldwasserMicali.textbookKeyGen`**. -/
theorem isStatCorrect_gmMatrixFamily_textbook (gen : ℕ → ProbComp ModulusDesc) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  SingleServerCPIRFamily.isStatCorrect_ofSeq (δs := fun _ n => 1 / 2 ^ n) fun n =>
    (isStatCorrect_gmMatrixCPIR_textbook gen (s n) (s n)).comap (proj_matrix_embed (s n))

/-! ### Adaptive Chosen-Index Privacy over Growing Index Types -/

/-- Growing-family adaptive chosen-index privacy step toward #12909 for `gmMatrixFamily` under
`blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus generator
`gen` under `QuadraticResiduosityHard` without any prime-size bounds, #5293 §3 / #5578;
uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hQR hs)
    (computableInPolyTime_gmMatrixEncodeWord hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily _ s)

/-- Growing-family adaptive chosen-index privacy step toward #12909 for `gmMatrixFamily` under
`textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard` with no Blum restriction or prime-size bounds,
#5293 §3 / #5578; uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hQR hs)
    (computableInPolyTime_gmMatrixEncodeWord hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily _ s)

/-! ### Communication -/

/-- **Communication of `gmMatrixFamily` under `blumKeyGen`**: at most
`gmMatrixWireBound (s n) (s n) (sizeBound n) = (12 K + 3) + 2 s (4 K + 1)` bits, i.e.
`O(√(N n) · K n)` for `N n = s n ^ 2` and prime bit-length cap `K n = sizeBound n`. -/
theorem hasCommBound_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmMatrixWireBound (s n) (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmMatrixCPIR_blum hupper (s n) (s n)).comap

/-- **Communication of `gmMatrixFamily` under `textbookKeyGen`**. -/
theorem hasCommBound_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmMatrixWireBound (s n) (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmMatrixCPIR_textbook hupper (s n) (s n)).comap

/-- The matrix wire bound is `O(√N · K)`: at most `20 * s * (K + 1)` for an `s × s` matrix with
prime bit-length cap `K`, whenever `s ≥ 1`. -/
theorem gmMatrixWireBound_le_sqrt_mul (s K : ℕ) (hs : 1 ≤ s) :
    gmMatrixWireBound s s K ≤ 20 * s * (K + 1) := by
  simp only [gmMatrixWireBound]
  nlinarith

/-! ### Honest-Party Efficiency -/

/-- **Strict-PPT query generation of `gmMatrixFamily`**, given strict-PPT key generation and a
unary polynomial-time side length `s`. -/
theorem isPPTOn_query_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encBits encBits)
      (fun ⟨n, i⟩ => (gmMatrixFamily keyGen s).query n i) := by
  have _ := computableInPolyTime_gmMatrixEncodeWord hs
  have hprog : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun (⟨n, w⟩ : ℕ × List Bool) => do
        let keys ← keyGen n
        let ct ← GoldwasserMicali.encryptWord n keys.1 (gmMatrixEncodeWord s n w)
        return (keys.2, encProd encBits encBits (keys.1, ct))) := by
    have hbit := GoldwasserMicali.isPPTOn_encryptWord
    change IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, bits⟩ => GoldwasserMicali.encryptWord n pk bits) at hbit
    realize_ppt
  have hview : ComputableInPolyTime (fun (x : Σ n, Fin (s n ^ 2)) => (x.1, encNat x.2.val))
      (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encUnary encBits) :=
    ComputableInPolyTime.sigmaView encUnary encBits (enc := fun n => encFinNat (s n ^ 2))
      (fun _ (i : Fin _) => encNat i.val) fun _ _ => rfl
  refine (hprog.preprocess hview).congr fun ⟨n, i⟩ => ?_
  dsimp only [gmMatrixFamily]
  simp only [SingleServerCPIRFamily.query_ofSeq, SingleServerCPIR.query_comap, gmMatrixCPIR,
    gmMatrixEncodeWord, ofBits_encNat, oneHotBits_eq_oneHotNat, finProdFinEquiv_symm_apply,
    Fin.modNat, Fin.val_cast]

/-- Word-level server answer of `gmMatrixFamily` on side length `s`, flattened database `db`, and
query `q`: for each row `a < s`, homomorphically select from the `s`-bit row slice of `db`. -/
@[expose] def gmMatrixAnswerWord (s : ℕ) (db q : List Bool) : List Bool :=
  encList encBits ((List.range s).map fun a =>
    encNat (gmHomDotNat (ofBits (undelimit (undelimit q)))
      ((db.drop (a * s)).take s) ((frames (dropDelimited q)).map ofBits)))

/-- The server answer of `gmMatrixFamily` is the word-level algorithm `gmMatrixAnswerWord` on the
flattened database `List.ofFn x`. -/
theorem answer_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (s : ℕ → ℕ)
    (n : ℕ) (x : Fin (s n ^ 2) → Bool) (q : List Bool) :
    (gmMatrixFamily keyGen s).answer n x q = gmMatrixAnswerWord (s n) (List.ofFn x) q := by
  simp only [gmMatrixFamily, SingleServerCPIRFamily.answer_ofSeq, SingleServerCPIR.answer_comap,
    gmMatrixCPIR, gmMatrixAnswerWord]
  congr 1
  apply List.ext_getElem (by simp)
  intro a h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hof : List.ofFn (x ∘ Fin.cast (sq (s n)).symm) = List.ofFn x :=
    List.ext_getElem (by simp [sq]) fun _ _ _ => by simp
  have hrow : List.ofFn (BitString.block (x ∘ Fin.cast (sq (s n)).symm) ⟨a, by simpa using h₁⟩) =
      ((List.ofFn x).drop (a * s n)).take (s n) := by
    rw [← BitString.listBlock_ofFn, BitString.listBlock, hof]
  rw [hrow]

private theorem computableInPolyTime_gmMatrixAnswerWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) => gmMatrixAnswerWord (s n) db q)
      (encProd encUnary (encProd (encList encBool) encBits)) encBits := by
  let E := encProd encUnary (encProd (encList encBool) encBits)
  have hN : ComputableInPolyTime
      (fun (⟨_, _, q⟩, _) => ofBits (undelimit (undelimit q))) (encProd E encUnary) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.undelimit.comp (by realize_ppt)))
  have hcts : ComputableInPolyTime
      (fun (⟨_, _, q⟩, _) => (frames (dropDelimited q)).map ofBits)
      (encProd E encUnary) (encList encNat) := by
    realize_ppt
  have hrow : ComputableInPolyTime
      (fun (⟨n, db, _⟩, a) => (db.drop (a * s n)).take (s n))
      (encProd E encUnary) (encList encBool) :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput (by realize_ppt) (by realize_ppt)) (by realize_ppt)
  have hrange : ComputableInPolyTime (fun ⟨n, _, _⟩ => List.range (s n)) E (encList encUnary) := by
    realize_ppt
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) (a : ℕ) =>
      encNat (gmHomDotNat (ofBits (undelimit (undelimit q)))
        ((db.drop (a * s n)).take (s n)) ((frames (dropDelimited q)).map ofBits)))
    hrange (computableInPolyTime_gmHomDotNat hN hrow hcts).encoding_comp).encoding_comp

/-- **Polynomial-time server answer of `gmMatrixFamily`** on `(1ⁿ, database, query)`, with the
database encoded in canonical index order by `encFinFn`. -/
theorem computableInPolyTime_answer_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, (Fin (s n ^ 2) → Bool) × List Bool) =>
        (gmMatrixFamily keyGen s).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encProd (encFinFn (s n ^ 2) encBool) encBits) encBits := by
  have hview := ComputableInPolyTime.sigmaView (β := fun n => (Fin (s n ^ 2) → Bool) × List Bool)
    (enc := fun n => encProd (encFinFn (s n ^ 2) encBool) encBits) encUnary
    (encProd (encList encBool) encBits) (fun _ p => (List.ofFn p.1, p.2)) fun _ _ => rfl
  have h := (computableInPolyTime_gmMatrixAnswerWord hs).comp hview
  simpa only [Function.comp_def, answer_gmMatrixFamily] using h

/-- Word-level reconstruction of `gmMatrixFamily`: decrypt the answer ciphertext of row
`j / s` of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixReconstructWord (s j : ℕ) (sk ans : List Bool) : Bool :=
  GoldwasserMicali.decrypt sk ((frames ans).getD (j / s) [])

private theorem computableInPolyTime_gmMatrixReconstructWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (⟨n, j, sk, ans⟩ : ℕ × ℕ × List Bool × List Bool) =>
        gmMatrixReconstructWord (s n) j sk ans)
      (encProd encUnary (encProd encNat (encProd encBits encBits))) encBool := by
  let E := encProd encUnary (encProd encNat (encProd encBits encBits))
  have hget : ComputableInPolyTime
      (fun ⟨n, j, _, ans⟩ => (frames ans).getD (j / s n) []) E encBits :=
    ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)
  have hsk : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => sk) E encBits := by realize_ppt
  exact GoldwasserMicali.computableInPolyTime_decrypt.comp (hsk.prod hget)

/-- **Polynomial-time reconstruction of `gmMatrixFamily`** on `(1ⁿ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, Fin (s n ^ 2) × List Bool × List Bool) =>
        let (i, sk, ans) := x.2
        encBool ((gmMatrixFamily keyGen s).reconstruct x.1 i sk ans))
      (encSigma encUnary fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits))
      encBits := by
  have hview := ComputableInPolyTime.sigmaView
    (β := fun n => Fin (s n ^ 2) × List Bool × List Bool)
    (enc := fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits)) encUnary
    (encProd encNat (encProd encBits encBits)) (fun _ (i, sk, ans) => (i.val, sk, ans))
    fun _ _ => rfl
  have h := ((computableInPolyTime_gmMatrixReconstructWord hs).comp hview).encoding_comp
  convert h using 2 with ⟨n, i, sk, ans⟩
  simp [gmMatrixFamily, SingleServerCPIRFamily.reconstruct_ofSeq,
    SingleServerCPIR.reconstruct_comap, gmMatrixCPIR, gmMatrixReconstructWord,
    finProdFinEquiv_symm_apply, Fin.divNat]

/-- **Honest-party efficiency of `gmMatrixFamily`**: strict-PPT query generation (given strict-PPT
key generation), and polynomial-time answer and reconstruction, for every unary polynomial-time
side length `s`. -/
theorem isEfficient_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily keyGen s).IsEfficient (fun n => encFinNat (s n ^ 2))
      (fun n => encFinFn (s n ^ 2) encBool) (fun _ => encBool) where
  query_isPPT := isPPTOn_query_gmMatrixFamily hkey hs
  answer_polyTime := computableInPolyTime_answer_gmMatrixFamily keyGen hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_gmMatrixFamily keyGen hs

/-! ### Simultaneous Headline Step -/

/-- Growing-family simultaneous security, sublinearity, and efficiency step toward #12909 for
`gmMatrixFamily` under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized
by a strict-PPT Blum-modulus sampler `gen` under `QuadraticResiduosityHard`, #5293 §3 / #5578;
uniform strict-PPT privacy model): perfect correctness, adaptive chosen-index privacy over
`Fin (s n ^ 2)`, `O(√(N n) · K n)` communication (strictly below `N n` once `8 * K n + 4 ≤ s n`),
and honest-party efficiency, for every unary polynomial-time side length `s`. -/
theorem gmMatrixFamily_blum_secure_sublinear_efficient {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s
    let B := fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun n => encFinNat (s n ^ 2)) ∧ P.HasCommBound B ∧
      (∀ n, 1 ≤ s n → B n ≤ 20 * s n * (sizeBound n + 1)) ∧
      (∀ n, 8 * sizeBound n + 4 ≤ s n → B n < s n ^ 2) ∧
      P.IsEfficient (fun n => encFinNat (s n ^ 2)) (fun n => encFinFn (s n ^ 2) encBool)
        (fun _ => encBool) :=
  ⟨isCorrect_gmMatrixFamily_blum hblum s,
    isChosenIndexPrivate_gmMatrixFamily_blum hblum hQR hs,
    hasCommBound_gmMatrixFamily_blum hupper s,
    fun n hn => gmMatrixWireBound_le_sqrt_mul (s n) (sizeBound n) hn,
    fun n h => by rw [sq]; exact gmMatrixWireBound_lt_sq h,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

end Cslib.Crypto.Protocols.PIR.Computational
