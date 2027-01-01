/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.DisjointPairs
public import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Razborov's canonical-pair completeness theorem for optimal proof systems

Razborov [Razborov1994] proved that if `UNSAT` admits an optimal Cook–Reckhow proof system `P`,
then Razborov's canonical disjoint `NP` pair `P.canonicalPair` is complete for `DisjointNP` under
polynomial-time promise reductions
(`Cslib.Complexity.ProofSystem.IsOptimal.canonicalPair_disjointNPComplete`; see also
[Pudlák][Pudlak2017]).

For any bit-string disjoint `NP` pair `X = (X.yes, X.no)`:

1. `X.no ∈ NP encBits` reduces in polynomial time via Cook–Levin (`CookLevin.SAT_npHard`) to `SAT`
   by a map `f_B : List Bool → CNF ℕ`, so `x ∈ X.no ↔ f_B x ∈ SAT`.
2. `X.yes ∈ NP encBits` is the projection of a witness set `W_A ∈ P` whose witnesses have length
   exactly `p_A(|x|)` for a polynomial `p_A`. An auxiliary proof system
   `Q : ProofSystem encCNF UNSAT` simulates `P` on `false`-tagged proofs (ensuring
   `UNSAT ⊆ Set.range Q`), and on `true`-tagged words encoding `(x, w)` outputs `f_B x` whenever
   `(x, w) ∈ W_A`—which is sound
   because `x ∈ X.yes` implies `x ∉ X.no` by `X.disjoint`, hence `f_B x ∈ UNSAT`.
3. Since `P` is optimal, `P` simulates `Q` with some polynomial overhead `q`. Mapping `x` to
   `⟨f_B x, (q.comp (2 * X + 2 + p_A)).eval |x|⟩` reduces `X` to `P.canonicalPair` in polynomial
   time.

Pulling `P.canonicalPair` back along the total polynomial-time decoder
`Cslib.Complexity.decoderCanonicalPairUnary` yields a complete bit-string disjoint `NP` pair
(`Cslib.Complexity.ProofSystem.IsOptimal.exists_disjointNPComplete_bits`), and taking the
contrapositive shows that `NoCompleteDisjointNPPair` rules out an optimal proof system for `UNSAT`
(`Cslib.Complexity.NoCompleteDisjointNPPair.noOptimalProofSystem`).

## Main definitions

* `Cslib.Complexity.decoderCanonicalPairUnary`: total polynomial-time decoder for
  `encCanonicalPairUnary`.

## Main results

* `Cslib.Complexity.ProofSystem.IsOptimal.canonicalPair_disjointNPComplete`: Razborov's
  canonical-pair completeness theorem on `CanonicalPairInstance` [Razborov1994],
  [Pudlak2017, Section 6].
* `Cslib.Complexity.ProofSystem.IsOptimal.exists_disjointNPComplete_bits`: an optimal proof system
  for `UNSAT` yields a `DisjointNPComplete` bit-string promise problem.
* `Cslib.Complexity.NoCompleteDisjointNPPair.noOptimalProofSystem`: if no complete disjoint `NP`
  pair exists, then `UNSAT` has no optimal proof system [Razborov1994], [Pudlak2017, Section 6].

## References

* [P. Pudlák, *Incompleteness in the finite domain*][Pudlak2017], Section 6
* [A. A. Razborov, *On provably disjoint NP-pairs*][Razborov1994]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Total polynomial-time decoder for `encCanonicalPairUnary`, decoding the framed `CNF ℕ` formula
with `cnfDecoder` and the unary proof-length bound with `Decoder.unary`. -/
def decoderCanonicalPairUnary : Decoder encCanonicalPairUnary :=
  (Decoder.pair cnfDecoder Decoder.unary).map
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.formula, x.bound))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- The CNF formula containing the empty clause `[[]]` is unsatisfiable. -/
theorem empty_clause_mem_UNSAT : ([[]] : CNF ℕ) ∈ UNSAT :=
  fun ⟨_, h⟩ => by simp at h

namespace ProofSystem

/-- Auxiliary proof system for `UNSAT` built from a base proof system `P`, a Cook–Levin reduction
`f_B` for `X.no`, and a witness set `W` in `P` for `X.yes`: `false`-tagged words run `P`, while
`true`-tagged words encoding `(x, w)` output `f_B x` when `(x, w) ∈ W` (and `[[]]` otherwise). -/
private noncomputable def auxProofSystem (P : ProofSystem encCNF UNSAT)
    (X : PromiseProblem (List Bool)) {f_B : List Bool → CNF ℕ}
    (hf_B : ComputableInPolyTime f_B encBits encCNF) (hf_B_iff : ∀ x, x ∈ X.no ↔ f_B x ∈ SAT)
    {W : Set (List Bool × List Bool)} (hW : W ∈ Complexity.P (encProd encBits encBits))
    (hWX : Prod.fst '' W = X.yes) : ProofSystem encCNF UNSAT where
  toFun π :=
    Sum.elim P.toFun
      (fun rest => if witnessAccepts Decoder.bits W rest then
        f_B (Cslib.Encoding.undelimit rest) else [[]])
      ((Decoder.sum Decoder.bits Decoder.bits).decode π)
  computable :=
    let hbranch := (computableInPolyTime_witnessAccepts Decoder.bits hW).ite'
      (hf_B.comp ComputableInPolyTime.undelimit) (const [[]])
    (sumElim P.computable hbranch).comp (Decoder.sum Decoder.bits Decoder.bits).computableInPolyTime
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      cases hdec : (Decoder.sum Decoder.bits Decoder.bits).decode π with
      | inl rest => exact P.mem rest
      | inr rest =>
        dsimp only [Sum.elim_inr]
        split_ifs with hv
        · have hyes : Cslib.Encoding.undelimit rest ∈ X.yes :=
            hWX ▸ ⟨_, (witnessAccepts_eq_true_iff _ _).1 hv, rfl⟩
          have hno : Cslib.Encoding.undelimit rest ∉ X.no := Set.disjoint_left.1 X.disjoint hyes
          exact fun hsat => hno ((hf_B_iff _).2 hsat)
        · exact empty_clause_mem_UNSAT
    · obtain ⟨π, hπ⟩ := P.exists_eq hφ
      refine ⟨encSum encBits encBits (.inl π), ?_⟩
      simp only [(Decoder.sum Decoder.bits Decoder.bits).decode_enc, Sum.elim_inl]
      exact hπ

private theorem auxProofSystem_inr_delimit_append (P : ProofSystem encCNF UNSAT)
    (X : PromiseProblem (List Bool)) {f_B : List Bool → CNF ℕ}
    (hf_B : ComputableInPolyTime f_B encBits encCNF) (hf_B_iff : ∀ x, x ∈ X.no ↔ f_B x ∈ SAT)
    {W : Set (List Bool × List Bool)} (hW : W ∈ Complexity.P (encProd encBits encBits))
    (hWX : Prod.fst '' W = X.yes) {x w : List Bool} (hxw : (x, w) ∈ W) :
    auxProofSystem P X hf_B hf_B_iff hW hWX
      (encSum encBits encBits (.inr (delimit x ++ w))) = f_B x := by
  have hv : witnessAccepts Decoder.bits W (delimit x ++ w) = true :=
    (witnessAccepts_eq_true_iff _ _).2 (by
      simpa only [verifierInstance, Decoder.bits, id_eq, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append] using hxw)
  simp only [auxProofSystem, (Decoder.sum Decoder.bits Decoder.bits).decode_enc, Sum.elim_inr,
    hv, ↓reduceIte, undelimit_delimit_append]

/-- **Razborov's canonical-pair completeness theorem** [Razborov1994], [Pudlak2017, Section 6]: if
`P` is an optimal Cook–Reckhow proof system for `UNSAT`, then its canonical disjoint `NP` pair
`P.canonicalPair` is complete for `DisjointNP`. -/
theorem IsOptimal.canonicalPair_disjointNPComplete {P : ProofSystem encCNF UNSAT}
    (hP : P.IsOptimal) : DisjointNPComplete encCanonicalPairUnary P.canonicalPair := by
  refine ⟨P.canonicalPair_mem_DisjointNP, fun X hX => ?_, decoderCanonicalPairUnary.range_mem_P⟩
  obtain ⟨f_B, hf_B, hf_B_iff⟩ := CookLevin.SAT_npHard encBits X.no hX.2
  obtain ⟨p_A, W, hW, hlen, hWX⟩ := mem_NP_iff_exists_length_eq.mp hX.1
  let Q := auxProofSystem P X hf_B hf_B_iff hW hWX
  obtain ⟨q, hq⟩ := hP Q
  let r : Polynomial ℕ := 2 * .X + 2 + p_A
  refine ⟨fun x => ⟨f_B x, (q.comp r).eval x.length⟩, by polytime,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [yes_canonicalPair]
    obtain ⟨w, hw, hxw⟩ := (mem_image_fst_iff_of_length_eq hlen x).1 (hWX ▸ hx)
    let π₀ : List Bool := encSum encBits encBits (.inr (delimit x ++ w))
    have hQπ₀ : Q π₀ = f_B x := auxProofSystem_inr_delimit_append P X hf_B hf_B_iff hW hWX hxw
    have hlen₀ : π₀.length = r.eval x.length := by
      enc_len [π₀, r, hw, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
    obtain ⟨π', hπ', hlen'⟩ := hq π₀
    refine ⟨π', hπ'.trans hQπ₀, ?_⟩
    dsimp only
    rw [Polynomial.eval_comp, ← hlen₀]
    exact hlen'
  · rw [no_canonicalPair]
    exact (hf_B_iff x).1 hx

/-- An optimal Cook–Reckhow proof system for `UNSAT` yields a complete bit-string disjoint `NP`
pair, obtained by pulling `P.canonicalPair` back along `decoderCanonicalPairUnary`. -/
theorem IsOptimal.exists_disjointNPComplete_bits {P : ProofSystem encCNF UNSAT}
    (hP : P.IsOptimal) : ∃ Q : PromiseProblem (List Bool), DisjointNPComplete encBits Q :=
  let D := decoderCanonicalPairUnary
  let hpair := hP.canonicalPair_disjointNPComplete
  ⟨P.canonicalPair.preimage D.decode,
    hpair.preimage_decode D
      ⟨(polyTimeReducible_preimage_decode D P.canonicalPair.yes).mem_NP hpair.1.1,
        (polyTimeReducible_preimage_decode D P.canonicalPair.no).mem_NP hpair.1.2⟩⟩

end ProofSystem

/-- **Contrapositive of Razborov's canonical-pair completeness theorem** [Razborov1994],
[Pudlak2017, Section 6]: if no complete disjoint `NP` pair exists, then `UNSAT` has no optimal
Cook–Reckhow proof system. -/
theorem NoCompleteDisjointNPPair.noOptimalProofSystem (h : NoCompleteDisjointNPPair) :
    ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal :=
  fun ⟨_, hP⟩ => h hP.exists_disjointNPComplete_bits

end Cslib.Complexity
