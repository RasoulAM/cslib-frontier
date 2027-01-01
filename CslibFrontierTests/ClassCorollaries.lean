/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.BPP.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Few
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.PP
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SPP.FewP
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Collapse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Polynomial.Countable -- shake: keep

/-! Structural corollaries of the class theorems: clients of the collapses on concrete encodings.
-/

namespace CslibFrontierTests.ClassCorollaries

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### `NP ⊆ BPP ⇒ PH = Σ₂` -/

/-- If `SAT ∈ BPP` (or `NP ⊆ BPP` uniformly), the polynomial hierarchy collapses to `Σ₂`,
so `Σ₃ ⊆ Σ₂` on bit strings. -/
example :
    (SAT ∈ BPP encCNF →
      PH encBits = SigmaP 2 encBits ∧ SigmaP 3 encBits ⊆ SigmaP 2 encBits) ∧
    ((∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB) →
      PH encBits = SigmaP 2 encBits ∧ SigmaP 3 encBits ⊆ SigmaP 2 encBits) :=
  ⟨fun h =>
    have hcol := PH_eq_SigmaP_two_of_SAT_mem_BPP h
    ⟨hcol, fun _ hL => hcol ▸ SigmaP_subset_PH 3 hL⟩,
   fun h =>
    have hcol := PH_eq_SigmaP_two_of_NP_subset_BPP h
    ⟨hcol, fun _ hL => hcol ▸ SigmaP_subset_PH 3 hL⟩⟩

/-! ### Oracles in `P` -/

/-- Every word: decided by the constant `true`. -/
theorem univ_mem_P : (Set.univ : Set (List Bool)) ∈ P encBits :=
  ⟨fun _ => true, .const true, fun _ => by simp⟩

example {α : Type} (enc : α ↪ List Bool) :
    PWithOracle Set.univ enc = P enc ∧
    NPWithOracle Set.univ enc = NP enc ∧
    RPWithOracle Set.univ enc = RP enc :=
  ⟨PWithOracle_eq_P univ_mem_P enc,
   NPWithOracle_eq_NP univ_mem_P enc,
   RPWithOracle_eq_RP univ_mem_P enc⟩

open Classical in
/-- The decision problem of all numbers, as a promise problem in `PromiseP` under the binary
encoding, is solved by an oracle language in `P`. -/
example : ∃ A ∈ P encBits,
    (PromiseProblem.ofSet (Set.univ : Set ℕ)).SolvedBy fun n => decide (encNat n ∈ A) :=
  exists_mem_P_solvedBy_of_mem_PromiseP Decoder.nat
    (ofSet_mem_PromiseP.2 ⟨fun _ => true, .const true, fun _ => by simp⟩)

/-- `RP` relative to the promise problem of all numbers is `RP`. -/
example {α : Type} (enc : α ↪ List Bool) :
    RPWithPromiseOracle (PromiseProblem.ofSet (Set.univ : Set ℕ)) encNat enc = RP enc :=
  RPWithPromiseOracle_eq_RP Decoder.nat
    (ofSet_mem_PromiseP.2 ⟨fun _ => true, .const true, fun _ => by simp⟩) enc

/-! ### Valiant–Vazirani collapses -/

example :
    (PromiseUSAT ∈ PromiseP encCNF →
      NP encBits = RP encBits ∧ SAT ∈ RP encCNF) ∧
    (USAT ∈ P encCNF →
      NP encCNF = RP encCNF ∧ SAT ∈ RP encCNF) :=
  ⟨fun h =>
    ⟨NP_eq_RP_of_PromiseUSAT_mem_PromiseP h encBits,
     NP_eq_RP_of_PromiseUSAT_mem_PromiseP h encCNF ▸ SAT.mem_NP⟩,
   fun h =>
    have hcol := NP_eq_RP_of_USAT_mem_P h encCNF
    ⟨hcol, hcol ▸ SAT.mem_NP⟩⟩

/-! ### `P^PP` and Toda's theorem -/

example {α : Type} (enc : α ↪ List Bool) :
    (Set.univ : Set (List Bool)) ∈ PWithPPOracle encBits ∧
    PWithOracle Set.univ enc ⊆ PWithPPOracle enc ∧
    (∃ A ∈ PP encBits, (Set.univ : Set (List Bool)) ∈ PWithOracle A encBits) ∧
    SAT ∈ PWithPPOracle encCNF :=
  ⟨PP_subset_PWithPPOracle (BPP_subset_PP (P_subset_BPP univ_mem_P)),
   PWithOracle_subset_PWithPPOracle (BPP_subset_PP (P_subset_BPP univ_mem_P)),
   mem_PWithPPOracle_iff_exists_mem_PP.mp (P_subset_PWithPPOracle univ_mem_P),
   PH_subset_PWithPPOracle (NP_subset_PH SAT.mem_NP)⟩

/-- Negative witness: `∃ A ∈ PP encBits, L ∈ PWithOracle A encBits` is non-vacuous, because
`PP encBits` and each `PWithOracle A encBits` are countable whereas `Set (List Bool)` is not. -/
example : ∃ L : Set (List Bool), ¬ ∃ A ∈ PP encBits, L ∈ PWithOracle A encBits := by
  classical
  have hPP_cnt : (PP encBits).Countable := by
    have : Countable {S : Set (List Bool × List Bool) // S ∈ P (encProd encBits encBits)} :=
      (countable_P (encProd encBits encBits)).to_subtype
    let decodePP : Polynomial ℕ × {S : Set (List Bool × List Bool) //
        S ∈ P (encProd encBits encBits)} → Set (List Bool) := fun q =>
      {a | 2 ^ q.1.eval a.length <
        2 * acceptCount (indicator q.2.val) a (q.1.eval a.length)}
    refine (Set.countable_range decodePP).mono ?_
    rintro A ⟨p, V, hV, hA⟩
    refine ⟨(p, ⟨{x | V x = true}, mem_P.mpr ⟨V, hV, fun _ => Iff.rfl⟩⟩), Set.ext fun a => ?_⟩
    simp only [decodePP, Set.mem_ofPred_eq, hA a, encBits_apply]
    rw [acceptCount_congr (W := V) fun r => by
      simp only [indicator, Set.mem_ofPred_eq]
      split_ifs with h
      · exact h.symm
      · exact (Bool.eq_false_iff.mpr h).symm]
  have hPWith_cnt (A : Set (List Bool)) : (PWithOracle A encBits).Countable := by
    let decodeP : ClockedOracleMachine → Set (List Bool) := fun M =>
      {x | M.acceptsWith A x = true}
    refine (Set.countable_range decodeP).mono ?_
    rintro L ⟨f, hf, hLf⟩
    obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_accept_eq hf
    refine ⟨M, Set.ext fun x => ?_⟩
    have hMx : M.acceptsWith A x = f x := hM x
    simp only [decodeP, Set.mem_ofPred_eq, hMx, hLf x]
  have hU_cnt : (⋃ A ∈ PP encBits, PWithOracle A encBits).Countable :=
    hPP_cnt.biUnion fun A _ => hPWith_cnt A
  obtain ⟨e, he⟩ := hU_cnt.exists_eq_range
    ⟨Set.univ, Set.mem_biUnion (BPP_subset_PP (P_subset_BPP univ_mem_P))
      (P_subset_PWithOracle _ _ univ_mem_P)⟩
  refine ⟨{x | x ∉ e x.length}, fun ⟨A, hA, hLA⟩ => ?_⟩
  have hmem : {x | x ∉ e x.length} ∈ Set.range e := he ▸ Set.mem_biUnion hA hLA
  obtain ⟨n, hn⟩ := hmem
  have h := congrFun (congrArg Membership.mem hn) (List.replicate n false)
  simp only [List.length_replicate, Set.mem_ofPred_eq] at h
  tauto

/-- Contrast witness: existentializing `encβ` makes `∃ β encβ B, B ∈ PP encβ ∧
L ∈ PWithOracle (encβ '' B) encBits` hold unconditionally for every `L : Set (List Bool)`. -/
example (L : Set (List Bool)) :
    ∃ (β : Type) (encβ : β ↪ List Bool) (B : Set β), B ∈ PP encβ ∧
      L ∈ PWithOracle (encβ '' B) encBits := by
  classical
  let encβ : {x : List Bool // x ∈ L} ↪ List Bool := ⟨Subtype.val, Subtype.val_injective⟩
  have himg : encβ '' (Set.univ : Set {x : List Bool // x ∈ L}) = L := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, encβ, Function.Embedding.coeFn_mk,
      Subtype.exists, exists_prop, exists_eq_right]
  refine ⟨{x : List Bool // x ∈ L}, encβ, Set.univ,
    BPP_subset_PP (P_subset_BPP Cslib.Complexity.univ_mem_P), ?_⟩
  rw [himg]
  exact (PolyTimeOracleProgram.of_query (input := encBits) (req := id)
    (Admissible := fun A => ∀ x, encBits x ∈ A ↔ x ∈ L)
    (Spec := fun g => ∀ x, x ∈ L ↔ g x = true)
    ComputableInPolyTime.id'
    fun A hA x => (hA x).symm.trans decide_eq_true_iff.symm).exists_computableInPolyTimeWithOracle
      (A := L) fun _ => Iff.rfl

/-- Binary search for the constant `1 ∈ #P` reads its bit `0` and terminates in three steps
on `5`. -/
example :
    (Set.univ : Set (List Bool)) ∈ PWithPPOracle encBits ∧
    (BinarySearch.step 5)^[3] (0, 3) = (5, 0) :=
  ⟨mem_PWithPPOracle_of_testBit SharpP.one_mem (p := 0) fun _ => by simp, by decide⟩

example {α : Type} (enc : α ↪ List Bool) :
    BPP enc ⊆ PWithPPOracle enc ∧ NP enc ⊆ PWithPPOracle enc :=
  ⟨(BPOp_P.symm.subset.trans (BPOp_mono P_subset_ParityP)).trans
     BPOp_ParityP_subset_PWithPPOracle,
   (NP_subset_PH.trans PH_subset_PWithSharpPOracle).trans PWithSharpPOracle_subset_PWithPPOracle⟩

/-- Binary search on the codes of a word, with one round more than its length, is strict oracle
PPT. -/
example : IsOraclePPTOn encBits encNat (fun w => OracleComp.interpret ProbOracleComp.query
    (BinarySearch.search w (w.length + 1))) :=
  BinarySearch.isOraclePPTOn_search .id' (by fun_prop)

open Classical in
/-- Binary search against the oracle of `k ≤ 5`, on codes `(u, k)`, finds `5` in three rounds. -/
example (u : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle {w | ∃ k ≤ 5, w = encProd encBits encNat (u, k)})
      (BinarySearch.search u 3) = 5 :=
  BinarySearch.interpret_id_search (fun k => ⟨fun ⟨j, hj, h⟩ =>
    (Prod.mk.inj ((encProd encBits encNat).injective h)).2 ▸ hj, fun hk => ⟨k, hk, rfl⟩⟩)
    (by norm_num)

/-! ### `FewP ⊆ SPP` -/

/-- Every word has exactly two accepted certificates of length one, so the problem of all words
is in `FewP` with ambiguity two. -/
theorem univ_mem_FewP_two : (Set.univ : Set (List Bool)) ∈ FewP encBits :=
  ⟨fun _ => 2, ⟨1, fun _ => true, .const true, fun _ => by simp⟩, 2, fun _ => by simp,
    fun _ => by simp⟩

/-- `P ⊆ UP ⊆ FewP ⊆ SPP` places `Set.univ` in `SPP`. -/
example : (Set.univ : Set (List Bool)) ∈ SPP encBits :=
  FewP_subset_SPP (UP_subset_FewP (P_subset_UP univ_mem_P))

/-- A two-witness `FewP` certificate also places `Set.univ` in `SPP`. -/
example : (Set.univ : Set (List Bool)) ∈ SPP encBits :=
  FewP_subset_SPP univ_mem_FewP_two

/-! ### `Few ⊆ SPP` -/

/-- The same `Few` witness has counts `0`, `1`, and `2` on words of lengths `0`, `1`, and `2`.
Its predicate accepts the zero and upper-bound counts but rejects the intermediate count. -/
example : {w : List Bool | w.length ≠ 1} ∈ SPP encBits := by
  let f : List Bool → ℕ := fun w => min w.length 2
  let V : List Bool × ℕ → Bool := fun x => decide (x.2 < 1) || decide (1 < x.2)
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    Decoder.unary.computableInPolyTime
  have hf : f ∈ SharpP encBits :=
    mem_SharpP_of_polyTime (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_min.comp (hlen.prod (.const 2))))
  apply Few_subset_SPP
  refine ⟨f, 2, V, hf, ?_, ?_, ?_⟩
  · intro w
    simpa only [f, Polynomial.eval_ofNat] using Nat.min_le_right w.length 2
  · exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_lt' (.snd encBits encNat) (.const 1))
      (ComputableInPolyTime.binary_lt' (.const 1) (.snd encBits encNat))
  · intro w
    change w.length ≠ 1 ↔ V (w, min w.length 2) = true
    simp only [V, Bool.or_eq_true, decide_eq_true_eq]
    rcases le_or_gt w.length 2 with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h.le]
      omega

/-! ### Metric reductions and `#P`-hardness -/

/-- Positive witness: `id : ℕ → ℕ` under `(encNat, encNat)` admits a metric reduction from
`n ↦ n + 1` via polynomial-time post-processing. -/
example : MetricReducible encNat encNat encNat encNat (fun n : ℕ => n + 1) id :=
  ⟨id, fun q => q.2 + 1, ComputableInPolyTime.id', by fun_prop, fun _ => rfl⟩

/-- Boundary witness: without a polynomial bound on `(encZ (g (r a))).length`, `id : ℕ → ℕ` under
`(encNat, encUnary)` receives a metric reduction from the non-polynomial-time map `n ↦ 2 ^ n`
(`encUnary → encUnary`) via exponential output-length inflation. -/
example :
    MetricReducible encUnary encNat encUnary encUnary (fun n : ℕ => 2 ^ n) id ∧
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
  refine ⟨⟨fun n => 2 ^ n, Prod.snd, ComputableInPolyTime.binary_two_pow,
    ComputableInPolyTime.snd encUnary encUnary, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨c, d, hcd⟩ := h.polyBounded_length.exists_le
  have hpb : PolynomiallyBounded (fun n : ℕ => c * (n + 1) ^ d) := by fun_prop
  obtain ⟨n, hn⟩ := hpb.eventually_lt_two_pow.exists
  have hle := hcd n
  simp only [encUnary_apply, List.length_replicate] at hle
  omega

/-- Boundary witness: without an output-length bound on `encZ (g (r a))`, `id : ℕ → ℕ` under
`(encNat, encUnary)` is `SharpPMetricHard`, because `r a = 2 ^ p(|encA a|)` pads `post` with
exponential unary input length to brute-force `#P`. -/
example : SharpPMetricHard encNat encUnary (id : ℕ → ℕ) := by
  intro α encA f hf
  obtain ⟨p, V, hV, hVf⟩ := mem_SharpP.mp hf
  let r : α → ℕ := fun a => 2 ^ p.eval (encA a).length
  let post : α × ℕ → ℕ := fun q =>
    (List.range q.2).countP fun i => V (q.1, Cslib.BitString.lowBits (p.eval (encA q.1).length) i)
  have hr : ComputableInPolyTime r encA encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encA))
  have hpost : ComputableInPolyTime post (encProd encA encUnary) encNat := by
    have hrange : ComputableInPolyTime (fun q : α × ℕ => List.range q.2)
        (encProd encA encUnary) (encList encNat) :=
      ComputableInPolyTime.range_binary.comp (ComputableInPolyTime.snd encA encUnary)
    have hwidth : ComputableInPolyTime
        (fun z : (α × ℕ) × ℕ => p.eval (encA z.1.1).length)
        (encProd (encProd encA encUnary) encNat) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length encA).comp
          ((ComputableInPolyTime.fst encA encUnary).comp
            (ComputableInPolyTime.fst (encProd encA encUnary) encNat)))
    have htest : ComputableInPolyTime
        (fun z : (α × ℕ) × ℕ =>
          V (z.1.1, Cslib.BitString.lowBits (p.eval (encA z.1.1).length) z.2))
        (encProd (encProd encA encUnary) encNat) encBool :=
      hV.comp (((ComputableInPolyTime.fst encA encUnary).comp
        (ComputableInPolyTime.fst (encProd encA encUnary) encNat)).prod
        (ComputableInPolyTime.bitsLow hwidth
          (ComputableInPolyTime.snd (encProd encA encUnary) encNat)))
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.countPWithInput hrange htest)
  refine ⟨r, post, hr, hpost, fun a => ?_⟩
  rw [hVf a, acceptCount]
  dsimp only [post, r, id_eq]
  rw [List.countP_range_eq_card_filter]
  exact (Finset.card_equiv (Cslib.BitString.equivFin (p.eval (encA a).length)).symm fun j => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Cslib.BitString.lowBits_eq_ofFn_equivFin_symm]).symm

end CslibFrontierTests.ClassCorollaries
