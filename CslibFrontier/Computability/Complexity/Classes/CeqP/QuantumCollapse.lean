/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BQP.Nondeterministic
public import CslibFrontier.Computability.Complexity.Classes.CeqP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.PP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.Counting.OracleSpace
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.PP.Bit
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import CslibFrontier.Computability.Complexity.Classes.QMA.Counting
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.Complexity.Classes.S2P.Cai
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Counting-class non-uniform collapses, oracle inclusions, and Köbler–Watanabe (`PH = ZPP^NP`)

This module develops structural collapses and oracle-class inclusions on canonical `MultiTapeTM`
and De Morgan `PPolyOn` models:

1. **Counting non-uniform equivalence**
   (`Cslib.Complexity.CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn`,
   `Cslib.Complexity.coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn`,
   `Cslib.Complexity.NQP_subset_PPolyOn_iff_PP_subset_PPolyOn`,
   `Cslib.Complexity.PWithPPOracle_subset_PPolyOn_iff_PP_subset_PPolyOn`,
   `Cslib.Complexity.SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn`):
   `C₌P ⊆ P/poly ↔ coC₌P ⊆ P/poly ↔ NQP ⊆ P/poly ↔ PP ⊆ P/poly ↔ P^PP ⊆ P/poly ↔
   SharpSATExact ∈ P/poly`. In particular, `C₌P ⊆ P/poly → PP ⊆ P/poly` uses `coNP ⊆ C₌P` for
   `NP ⊆ P/poly`, encodes exact verifier counts in `C₌P`, and eliminates the existential witness
   count in `P/poly` via `PPolyOn.exists_of_computableInPolyTime_length` [KarpLipton1980].
2. **`MA` collapse of counting classes under `PP ⊆ P/poly`**
   (`Cslib.Complexity.PP_eq_MA_of_PP_subset_PPolyOn`,
   `Cslib.Complexity.PWithPPOracle_eq_MA_of_PP_subset_PPolyOn`,
   `Cslib.Complexity.PH_eq_MA_of_PP_subset_PPolyOn`,
   `Cslib.Complexity.QMA_eq_MA_of_PP_subset_PPolyOn`):
   applying `SharpSATExact_mem_MA_of_PP_subset_PPolyOn` [LundFortnowKarloffNisan1992],
   [Vinodchandran2005] to `exists_SharpP_testBit_of_mem_PP` collapses `PP = MA`, whence
   `O ∈ PP ⊆ Σ₂^P` collapses `NP^O ⊆ Σ₃^P ⊆ PH = MA`, yielding `PP = P^PP = QMA = PH = MA`.
   (Note that the converse `PP = MA → PP ⊆ P/poly` is open because `MA ⊆ P/poly` is open.)
3. **Counting-oracle inclusions**
   (`Cslib.Complexity.PP_subset_NPWithOracle_image_SharpSATExact`,
   `Cslib.Complexity.image_SAT_mem_PWithOracle_image_SharpSATExact`,
   `Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SharpSATExact`):
   `PP ⊆ NP^{SharpSATExact}`, `SAT ∈ P^{SharpSATExact}`, and `S₂P ⊆ ZPP^{SharpSATExact}`.
4. **Köbler–Watanabe / Cai collapse (`NP ⊆ P/poly → PH = ZPP^NP`)**
   (`Cslib.Complexity.PH_eq_ZPPNP_of_SAT`,
   `Cslib.Complexity.PH_eq_ZPPNP_of_NP_subset_PPoly` [KoeblerWatanabe1998], [Cai2007]):
   combining Cai–Sengupta `PH = S₂P` with `S₂P ⊆ ZPP^NP ⊆ Σ₂^P ⊆ PH`.

## Main results

* `Cslib.Complexity.mem_CeqP_image`: decodable images of `C₌P` problems lie in `C₌P` on bitstrings.
* `Cslib.Complexity.CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn`,
  `Cslib.Complexity.coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn`,
  `Cslib.Complexity.NQP_subset_PPolyOn_iff_PP_subset_PPolyOn`,
  `Cslib.Complexity.PWithPPOracle_subset_PPolyOn_iff_PP_subset_PPolyOn`,
  `Cslib.Complexity.SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn`: counting non-uniform
  collapse equivalences.
* `Cslib.Complexity.PP_eq_MA_of_PP_subset_PPolyOn`,
  `Cslib.Complexity.PWithPPOracle_eq_MA_of_PP_subset_PPolyOn`,
  `Cslib.Complexity.PH_eq_MA_of_PP_subset_PPolyOn`,
  `Cslib.Complexity.QMA_eq_MA_of_PP_subset_PPolyOn`: `MA` collapses under `PP ⊆ P/poly`.
* `Cslib.Complexity.PP_subset_NPWithOracle_image_SharpSATExact`,
  `Cslib.Complexity.image_SAT_mem_PWithOracle_image_SharpSATExact`,
  `Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SharpSATExact`: counting-oracle inclusions.
* `Cslib.Complexity.PH_eq_ZPPNP_of_SAT`, `Cslib.Complexity.PH_eq_ZPPNP_of_NP_subset_PPoly`:
  Köbler–Watanabe collapse `NP ⊆ P/poly → PH = ZPP^NP`.

## References

* [J.-Y. Cai, *$S_2^p \subseteq \mathrm{ZPP}^{\mathrm{NP}}$*][Cai2007]
* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994]
* [S. Fenner, F. Green, S. Homer, R. Pruim, *Determining acceptance possibility for a quantum
  computation is hard for the polynomial hierarchy*][FennerGreenHomerPruim1999]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [J. Köbler, O. Watanabe, *New Collapse Consequences of NP Having Small Circuits*]
  [KoeblerWatanabe1998]
* [L. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [N. V. Vinodchandran, *A note on the circuit complexity of PP*][Vinodchandran2005]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Cslib.Logic.PL Finset Turing.MultiTapeTM

/-! ### 1. Images of `C₌P`, oracle characterization of `P^PP`, and 5-way `P/poly` equivalence -/

/-- **Images of problems in `C₌P`**: when `encB` has a polynomial-time decoder, `encB '' B ∈ C₌P`
on bitstrings by assigning the nonzero gap `1` to malformed words. -/
theorem mem_CeqP_image {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : B ∈ CeqP encB) : encB '' B ∈ CeqP encBits := by
  obtain ⟨g, hg, hBg⟩ := hB
  let isCode : List Bool → Bool := fun w => decide (encB (D.decode w) = w)
  have hisCode : ComputableInPolyTime isCode encBits encBool :=
    ComputableInPolyTime.decide_eq' (D.computableInPolyTime.of_enc_eq fun _ => rfl) .id'
  have hg' : (fun w => if isCode w = true then g (D.decode w) else 1) ∈ GapP encBits :=
    GapP.ite_mem hisCode (GapP.comp_mem hg D.computableInPolyTime) GapP.one_mem
  refine ⟨_, hg', fun w => ?_⟩
  by_cases hc : encB (D.decode w) = w
  · have ht : isCode w = true := decide_eq_true hc
    simp only [ht, ↓reduceIte]
    exact ⟨fun ⟨b, hb, hbw⟩ => by
        have hdb : D.decode w = b := hbw ▸ D.decode_enc b
        exact hdb ▸ (hBg b).1 hb,
      fun hg0 => ⟨D.decode w, (hBg (D.decode w)).2 hg0, hc⟩⟩
  · have hf : isCode w = false := decide_eq_false hc
    simp only [hf, Bool.false_eq_true, ↓reduceIte, one_ne_zero, iff_false]
    rintro ⟨b, -, rfl⟩
    exact hc (congrArg encB (D.decode_enc b))

/-- **`P^PP = ⋃ O ∈ PP, P^O`**: the polymorphic encoded-oracle class `PWithPPOracle` coincides with
the union of `PWithOracle O` over all bitstring `PP` oracles `O`. -/
private theorem PWithPPOracle_eq_biUnion_PWithOracle {α : Type} (enc : α ↪ List Bool) :
    PWithPPOracle enc = ⋃ O ∈ PP encBits, PWithOracle O enc := by
  apply Set.Subset.antisymm
  · rintro L ⟨β, encβ, B, hB, hprog⟩
    obtain ⟨A, hA, hAB⟩ := exists_PP_extension hB
    obtain ⟨g, hg, hLg⟩ := hprog.exists_computableInPolyTimeWithOracle hAB
    exact Set.mem_biUnion hA ⟨g, hg, hLg⟩
  · exact Set.iUnion₂_subset fun _ hO => PWithOracle_subset_PWithPPOracle hO

/-- **`C₌P ⊆ P/poly → PP ⊆ P/poly`**: from `coNP ⊆ C₌P ⊆ P/poly` we get `NP ⊆ P/poly`, and every
`PP` membership condition `2 ^ p(|x|) < 2 * acceptCount V x (p(|x|))` existentially guesses the
`(p(|x|) + 1)`-bit binary representation of `acceptCount V x (p(|x|))`, checked in `C₌P ⊆ P/poly`
and eliminated via `PPolyOn.exists_of_computableInPolyTime_length`. -/
private theorem PP_subset_PPolyOn_of_CeqP_subset_PPolyOn (hCeq : CeqP encBits ⊆ PPolyOn encBits) :
    PP encBits ⊆ PPolyOn encBits := by
  have hNP : NP encBits ⊆ PPolyOn encBits := fun A hA => by
    have hAc : Aᶜ ∈ PPolyOn encBits := hCeq (coNP_subset_CeqP (by simpa [mem_coNP] using hA))
    simpa only [compl_mem_PPolyOn_iff] using hAc
  rintro L ⟨p, V, hV, hLV⟩
  let R_gt : Set (List Bool × List Bool) :=
    {q | 2 ^ p.eval q.1.length < 2 * BitString.binaryValue q.2}
  let R_eq : Set (List Bool × List Bool) :=
    {q | acceptCount V q.1 (p.eval q.1.length) = BitString.binaryValue q.2}
  have hR_gt_P : R_gt ∈ P (encProd encBits encBits) := by
    let test : List Bool × List Bool → Bool := fun q =>
      decide (2 ^ p.eval q.1.length < 2 * BitString.binaryValue q.2)
    have htest : ComputableInPolyTime test (encProd encBits encBits) encBool := by
      open ComputableInPolyTime in
      have := unary_eval p
      have := binary_two_pow
      have := bitsBinaryValue
      exact binary_lt' (by polytime) (binary_mul' (const 2) (by polytime))
    exact ⟨test, htest, fun q => by simp only [R_gt, test, Set.mem_ofPred_eq, decide_eq_true_eq]⟩
  have hR_eq_Ceq : R_eq ∈ CeqP (encProd encBits encBits) := by
    refine mem_CeqP_iff_exists_SharpP.mpr ⟨fun q => acceptCount V q.1 (p.eval q.1.length),
      SharpP.comp_mem ⟨p, V, hV, fun _ => rfl⟩ (.fst encBits encBits),
      fun q => BitString.binaryValue q.2,
      mem_SharpP_of_polyTime (ComputableInPolyTime.bitsBinaryValue.comp (.snd encBits encBits)),
      fun _ => Iff.rfl⟩
  have hR_Ceq : R_gt ∩ R_eq ∈ CeqP (encProd encBits encBits) :=
    inter_mem_CeqP (coNP_subset_CeqP (P_subset_coNP hR_gt_P)) hR_eq_Ceq
  have hR_PPoly : R_gt ∩ R_eq ∈ PPolyOn (encProd encBits encBits) :=
    PolyTimeReducible.mem_PPolyOn
      ⟨encProd encBits encBits, .of_eq fun _ => rfl, fun q =>
        (encProd encBits encBits).injective.mem_set_image.symm⟩
      (hCeq (mem_CeqP_image (Decoder.pair Decoder.bits Decoder.bits) hR_Ceq))
  have hN : ComputableInPolyTime (fun x : List Bool => p.eval x.length + 1) encBits encUnary := by
    have := ComputableInPolyTime.unary_eval p
    polytime
  have hEx : {x : List Bool | ∃ u : List Bool, u.length = p.eval x.length + 1 ∧
      (x, u) ∈ R_gt ∩ R_eq} ∈ PPolyOn encBits :=
    PPolyOn.exists_of_computableInPolyTime_length hNP hN hR_PPoly
  convert hEx using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, R_gt, R_eq, hLV x, encBits_apply]
  constructor
  · intro hgt
    have hlt : acceptCount V x (p.eval x.length) < 2 ^ (p.eval x.length + 1) := by
      have hle := acceptCount_le_two_pow (V := V) (a := x) (n := p.eval x.length)
      rw [pow_succ']
      have : 0 < 2 ^ p.eval x.length := by positivity
      omega
    obtain ⟨u, hu⟩ := BitString.exists_binaryValue_eq hlt
    exact ⟨List.ofFn u, List.length_ofFn, hu.symm ▸ hgt, hu.symm⟩
  · rintro ⟨u, -, hgt, heq⟩
    rwa [heq]

/-- **`C₌P ⊆ P/poly ↔ PP ⊆ P/poly`** over bitstrings. -/
theorem CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn :
    CeqP encBits ⊆ PPolyOn encBits ↔ PP encBits ⊆ PPolyOn encBits :=
  ⟨PP_subset_PPolyOn_of_CeqP_subset_PPolyOn, CeqP_subset_PP.trans⟩

/-- **`coC₌P ⊆ P/poly ↔ PP ⊆ P/poly`** over bitstrings. -/
theorem coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn :
    coCeqP encBits ⊆ PPolyOn encBits ↔ PP encBits ⊆ PPolyOn encBits :=
  ⟨fun h => PP_subset_PPolyOn_of_CeqP_subset_PPolyOn fun _ hA =>
      compl_mem_PPolyOn_iff.mp (h (compl_mem_coCeqP.mpr hA)),
    coCeqP_subset_PP.trans⟩

/-- **`NQP ⊆ P/poly ↔ PP ⊆ P/poly`** over bitstrings (via `NQP = coC₌P`
[FennerGreenHomerPruim1999]). -/
theorem NQP_subset_PPolyOn_iff_PP_subset_PPolyOn :
    NQP encBits ⊆ PPolyOn encBits ↔ PP encBits ⊆ PPolyOn encBits := by
  rw [NQP_eq_coCeqP]
  exact coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn

/-- **`P^PP ⊆ P/poly ↔ PP ⊆ P/poly`** over bitstrings. -/
theorem PWithPPOracle_subset_PPolyOn_iff_PP_subset_PPolyOn :
    PWithPPOracle encBits ⊆ PPolyOn encBits ↔ PP encBits ⊆ PPolyOn encBits := by
  refine ⟨PP_subset_PWithPPOracle.trans, fun hPP L hL => ?_⟩
  rw [PWithPPOracle_eq_biUnion_PWithOracle] at hL
  obtain ⟨O, hO, hLO⟩ := Set.mem_iUnion₂.mp hL
  exact PWithOracle_subset_PPolyOn_of_mem_PPolyOn (hPP hO) encBits hLO

/-- **`SharpSATExact ∈ P/poly ↔ PP ⊆ P/poly`**: `SharpSATExact` is `C₌P`-complete, so giving it
polynomial-size Boolean circuits is equivalent to `PP ⊆ P/poly`. -/
theorem SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn :
    SharpSATExact ∈ PPolyOn encSharpSATTarget ↔ PP encBits ⊆ PPolyOn encBits := by
  rw [← CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn]
  exact ⟨fun h A hA => (SharpSATExact_ceqPComplete.2 encBits A hA).mem_PPolyOn h,
    fun h => PolyTimeReducible.mem_PPolyOn
      ⟨encSharpSATTarget, .of_eq fun _ => rfl, fun _ =>
        encSharpSATTarget.injective.mem_set_image.symm⟩
      (h (mem_CeqP_image (Decoder.map (cnfDecoder.pair Decoder.nat)
        (fun p => ⟨p.1, p.2⟩) (fun x => (x.formula, x.target))
        (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)) SharpSATExact_ceqPComplete.1))⟩

/-! ### 2. `MA` collapse of counting classes under `PP ⊆ P/poly` -/

private theorem card_filter_ofFn_congr {n m : ℕ} (h : n = m) {P : List Bool → Prop}
    [DecidablePred P] :
    (univ.filter fun r : Fin n → Bool => P (List.ofFn r)).card =
      (univ.filter fun r : Fin m → Bool => P (List.ofFn r)).card := by
  subst h
  rfl

private theorem inter_mem_MA_of_mem_P {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ P enc) (hB : B ∈ MA enc) : A ∩ B ∈ MA enc := by
  obtain ⟨d, hd, hAd⟩ := hA
  obtain ⟨q, p, V, hV, hVB⟩ := hB
  refine ⟨q, p, fun z => d z.1 && V z, by polytime, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨haA, haB⟩
    have hda : d a = true := (hAd a).1 haA
    obtain ⟨y, hy⟩ := (hVB a).1 haB
    refine ⟨y, ?_⟩
    simpa only [BoundedErrorAt, hda, Bool.true_and] using hy
  · intro ha y
    by_cases haA : a ∈ A
    · have hda : d a = true := (hAd a).1 haA
      simpa only [BoundedErrorAt, hda, Bool.true_and] using (hVB a).2 (fun haB => ha ⟨haA, haB⟩) y
    · have hda : d a = false := Bool.eq_false_iff.2 fun ht => haA ((hAd a).2 ht)
      simp only [BoundedErrorAt, hda, Bool.false_and, Finset.filter_true, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega

private theorem exists_mem_MA {α : Type} {enc : α ↪ List Bool} {k : Polynomial ℕ}
    {B : Set (α × List Bool)} (hB : B ∈ MA (encProd enc encBits)) :
    {a : α | ∃ w : List Bool, w.length = k.eval (enc a).length ∧ (a, w) ∈ B} ∈ MA enc := by
  obtain ⟨q, p, V, hV, hVB⟩ := hB
  let L : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + 1 + k
  have hlen (a : α) {w : List Bool} (hw : w.length = k.eval (enc a).length) :
      (encProd enc encBits (a, w)).length = L.eval (enc a).length := by
    simp only [length_encProd, encBits_apply, hw, L, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  let V' : α × List Bool → Bool := fun z =>
    let cut := k.eval (enc z.1).length
    V ((z.1, z.2.take cut), z.2.drop cut)
  have hV' : ComputableInPolyTime V' (encProd enc encBits) encBool := by
    have := ComputableInPolyTime.unary_eval k
    have := ComputableInPolyTime.encoding_length enc
    polytime [V']
  refine ⟨k + q.comp L, p.comp L, V', hV', fun a => ?_⟩
  have hq' : (k + q.comp L).eval (enc a).length =
      k.eval (enc a).length + q.eval (L.eval (enc a).length) := by
    simp only [Polynomial.eval_add, Polynomial.eval_comp]
  have hp' : (p.comp L).eval (enc a).length = p.eval (L.eval (enc a).length) :=
    Polynomial.eval_comp
  constructor
  · rintro ⟨w, hw, haB⟩
    have hm : (encProd enc encBits (a, w)).length = L.eval (enc a).length := hlen a hw
    have hp_eq : (p.comp L).eval (enc a).length = p.eval (encProd enc encBits (a, w)).length := by
      rw [hp', hm]
    obtain ⟨y₀, hy₀⟩ := (hVB (a, w)).1 haB
    let y : Fin ((k + q.comp L).eval (enc a).length) → Bool :=
      BitString.ofList _ (w ++ List.ofFn y₀)
    have hylen : (w ++ List.ofFn y₀).length = (k + q.comp L).eval (enc a).length := by
      simp only [List.length_append, hw, List.length_ofFn, hm, hq']
    refine ⟨y, ?_⟩
    dsimp only [BoundedErrorAt] at hy₀ ⊢
    have hrew (r : List Bool) :
        V' (a, List.ofFn y ++ r) = V ((a, w), List.ofFn y₀ ++ r) := by
      simp only [V', y, BitString.ofFn_ofList hylen, List.append_assoc,
        List.take_left' hw, List.drop_left' hw]
    simp_rw [hrew]
    rw [card_filter_ofFn_congr hp_eq (P := fun r => V ((a, w), List.ofFn y₀ ++ r) = true), hp_eq]
    exact hy₀
  · intro hnot y
    let w := (List.ofFn y).take (k.eval (enc a).length)
    have hw : w.length = k.eval (enc a).length := by
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
    have hm : (encProd enc encBits (a, w)).length = L.eval (enc a).length := hlen a hw
    have hp_eq : (p.comp L).eval (enc a).length = p.eval (encProd enc encBits (a, w)).length := by
      rw [hp', hm]
    let y₀_list := (List.ofFn y).drop (k.eval (enc a).length)
    have hy₀_len : y₀_list.length = q.eval (encProd enc encBits (a, w)).length := by
      rw [List.length_drop, List.length_ofFn, hm, hq']
      omega
    let y₀ : Fin (q.eval (encProd enc encBits (a, w)).length) → Bool :=
      BitString.ofList _ y₀_list
    have hsplit : List.ofFn y = w ++ List.ofFn y₀ := by
      rw [BitString.ofFn_ofList hy₀_len]
      exact (List.take_append_drop _ _).symm
    have hy₀ := (hVB (a, w)).2 (fun haB => hnot ⟨w, hw, haB⟩) y₀
    dsimp only [BoundedErrorAt] at hy₀ ⊢
    have hrew (r : List Bool) :
        V' (a, List.ofFn y ++ r) = V ((a, w), List.ofFn y₀ ++ r) := by
      simp only [V', hsplit, List.append_assoc, List.take_left' hw, List.drop_left' hw]
    simp_rw [hrew]
    rw [card_filter_ofFn_congr hp_eq (P := fun r => V ((a, w), List.ofFn y₀ ++ r) = false), hp_eq]
    exact hy₀

/-- Existence of a `(B + 1)`-bit binary witness for `SharpSAT φ` satisfying bit test `k`. -/
private theorem testBit_SharpSAT_iff_exists_binaryWitness {φ : CNF ℕ} {B k : ℕ}
    (hB : (encCNF φ).length ≤ B) :
    (SharpSAT φ).testBit k = true ↔
      ∃ w : List Bool, w.length = B + 1 ∧
        (BitString.binaryValue w).testBit k = true ∧
        SharpSAT φ = BitString.binaryValue w := by
  constructor
  · intro hbit_t
    have hlt : SharpSAT φ < 2 ^ (B + 1) := by
      have h2 : φ.numVars ≤ B :=
        ((CNF.numVars_le_length_vars φ).trans (SAT.length_vars_le φ)).trans hB
      exact (CNF.modelCount_le_two_pow_numVars φ).trans_lt
        (Nat.pow_lt_pow_right one_lt_two (by omega))
    obtain ⟨u, hu⟩ := BitString.exists_binaryValue_eq hlt
    exact ⟨List.ofFn u, List.length_ofFn, hu.symm ▸ hbit_t, hu.symm⟩
  · rintro ⟨w, -, hbit_t, heq⟩
    rwa [heq]

private theorem mem_MA_of_SharpP_testBit_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) {L : Set α} {f : α → ℕ} (hf : f ∈ SharpP enc)
    {q : Polynomial ℕ} (hLq : ∀ a, a ∈ L ↔ (f a).testBit (q.eval (enc a).length) = true) :
    L ∈ MA enc := by
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  obtain ⟨B_len, hB_len⟩ :=
    ((ComputableInPolyTime.encoding_length encCNF).comp' hr).polyBounded.exists_polynomial
  let K_bits : Polynomial ℕ := B_len + 1
  have := ComputableInPolyTime.bitsBinaryValue
  have := ComputableInPolyTime.unary_eval q
  have := ComputableInPolyTime.encoding_length enc
  have hbit_P : {z : α × List Bool |
      (BitString.binaryValue z.2).testBit (q.eval (enc z.1).length) = true} ∈
      P (encProd enc encBits) :=
    ⟨_, ComputableInPolyTime.binary_testBit (by polytime) (by polytime), fun _ => Iff.rfl⟩
  have hsat_MA : {z : α × List Bool | ⟨r z.1, BitString.binaryValue z.2⟩ ∈ SharpSATExact} ∈
      MA (encProd enc encBits) :=
    PolyTimeReducible.mem_MA
      ⟨fun z => ⟨r z.1, BitString.binaryValue z.2⟩, by polytime, fun _ => Iff.rfl⟩
      (SharpSATExact_mem_MA_of_PP_subset_PPolyOn hPP)
  have hEx : {a : α | ∃ w : List Bool, w.length = K_bits.eval (enc a).length ∧
      (a, w) ∈ {z : α × List Bool |
        (BitString.binaryValue z.2).testBit (q.eval (enc z.1).length) = true} ∩
      {z : α × List Bool | ⟨r z.1, BitString.binaryValue z.2⟩ ∈ SharpSATExact}} ∈ MA enc :=
    exists_mem_MA (inter_mem_MA_of_mem_P hbit_P hsat_MA)
  convert hEx using 1
  ext a
  simpa only [Set.mem_ofPred_eq, Set.mem_inter_iff, SharpSATExact, hLq a, hfr a, K_bits,
    Polynomial.eval_add, Polynomial.eval_one] using
    testBit_SharpSAT_iff_exists_binaryWitness (hB_len a)

/-- **`PP = MA` under `PP ⊆ P/poly`** [LundFortnowKarloffNisan1992], [Vinodchandran2005]. -/
theorem PP_eq_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PP enc = MA enc := by
  refine Set.Subset.antisymm (fun L hL => ?_) MA_subset_PP
  obtain ⟨_, hf, _, hLq⟩ := exists_SharpP_testBit_of_mem_PP hL
  exact mem_MA_of_SharpP_testBit_of_PP_subset_PPolyOn hPP hf hLq

/-- **`PH = MA` under `PP ⊆ P/poly`**. -/
theorem PH_eq_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PH enc = MA enc :=
  Set.Subset.antisymm (PH_subset_MA_of_PP_subset_PPolyOn hPP)
    (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2))

/-- Under `PP ⊆ P/poly`, `NP^O ⊆ MA` for every oracle `O ∈ PP` (since `O ∈ PP = MA ⊆ Σ₂^P` places
`NP^O ⊆ Σ₃^P ⊆ PH = MA`). -/
private theorem NPWithOracle_subset_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) {O : Set (List Bool)} (hO : O ∈ PP encBits) :
    NPWithOracle O enc ⊆ MA enc := by
  have hO_S2 : O ∈ SigmaP 2 encBits :=
    MA_subset_SigmaP_two (PP_eq_MA_of_PP_subset_PPolyOn hPP ▸ hO)
  exact (NPWithOracle_subset_SigmaP_succ hO_S2).trans
    ((SigmaP_subset_PH 3).trans (PH_subset_MA_of_PP_subset_PPolyOn hPP))

/-- **`P^O ⊆ MA` under `PP ⊆ P/poly`** for every `O ∈ PP`. -/
private theorem PWithOracle_subset_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) {O : Set (List Bool)} (hO : O ∈ PP encBits) :
    PWithOracle O enc ⊆ MA enc :=
  (PWithOracle_subset_NPWithOracle O enc).trans
    (NPWithOracle_subset_MA_of_PP_subset_PPolyOn hPP hO)

/-- **`P^PP = MA` under `PP ⊆ P/poly`**. -/
theorem PWithPPOracle_eq_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PWithPPOracle enc = MA enc := by
  refine Set.Subset.antisymm ?_ (MA_subset_PP.trans PP_subset_PWithPPOracle)
  rw [PWithPPOracle_eq_biUnion_PWithOracle]
  exact Set.iUnion₂_subset fun _ hO => PWithOracle_subset_MA_of_PP_subset_PPolyOn hPP hO

/-- **`QMA = MA` under `PP ⊆ P/poly`**. -/
theorem QMA_eq_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : QMA enc = MA enc :=
  Set.Subset.antisymm (QMA_subset_PP.trans (PP_eq_MA_of_PP_subset_PPolyOn hPP).subset) MA_subset_QMA

/-! ### 3. Counting-oracle and probabilistic-oracle inclusions -/

/-- **`PP ⊆ NP^{SharpSATExact}`**: guessing the exact `#SAT` count of the parsimonious Cook–Levin
reduction and checking it with one query to `encSharpSATTarget '' SharpSATExact` places `PP` in
`NP^{C₌P}`. -/
theorem PP_subset_NPWithOracle_image_SharpSATExact {α : Type} (enc : α ↪ List Bool) :
    PP enc ⊆ NPWithOracle (encSharpSATTarget '' SharpSATExact) enc := by
  classical
  intro L hL
  obtain ⟨f, hf, q, hLq⟩ := exists_SharpP_testBit_of_mem_PP hL
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  open ComputableInPolyTime in
  obtain ⟨B_len, hB_len⟩ := ((encoding_length encCNF).comp' hr).polyBounded.exists_polynomial
  let K_bits : Polynomial ℕ := B_len + 1
  let V : α × List Bool → Bool := fun z =>
    let K := BitString.binaryValue z.2
    K.testBit (q.eval (enc z.1).length) &&
      decide (encSharpSATTarget ⟨r z.1, K⟩ ∈ encSharpSATTarget '' SharpSATExact)
  have := unary_eval q
  have := encoding_length enc
  have := bitsBinaryValue
  have hbit : ComputableInPolyTime
      (fun z : α × List Bool => (BitString.binaryValue z.2).testBit (q.eval (enc z.1).length))
      (encProd enc encBits) encBool :=
    binary_testBit (by polytime) (by polytime)
  have hmem : ComputableInPolyTimeWithOracle (encSharpSATTarget '' SharpSATExact)
      (fun z : α × List Bool =>
        decide (encSharpSATTarget ⟨r z.1, BitString.binaryValue z.2⟩ ∈
          encSharpSATTarget '' SharpSATExact))
      (encProd enc encBits) encBool :=
    (computableInPolyTimeWithOracle_mem (encSharpSATTarget '' SharpSATExact)).preprocess
      (encoding_comp (input := encProd enc encBits) (output := encSharpSATTarget)
        (f := fun z : α × List Bool => (⟨r z.1, BitString.binaryValue z.2⟩ : SharpSATTarget))
        (by polytime))
  have hV : ComputableInPolyTimeWithOracle (encSharpSATTarget '' SharpSATExact) V
      (encProd enc encBits) encBool :=
    (hbit.computableInPolyTimeWithOracle _ |>.prod hmem).map bool_and
  refine mem_NPWithOracle.2 ⟨K_bits, V, hV, fun a => ?_⟩
  simpa only [V, Bool.and_eq_true, decide_eq_true_eq, encSharpSATTarget.injective.mem_set_image,
    SharpSATExact, Set.mem_ofPred_eq, hLq a, hfr a, K_bits, Polynomial.eval_add,
    Polynomial.eval_one] using testBit_SharpSAT_iff_exists_binaryWitness (hB_len a)

/-- `encCNF '' SAT ∈ P^{SharpSATExact}` (since `SATᶜ ∈ coNP ⊆ C₌P` reduces to `SharpSATExact` and
`P^A` is closed under complement). -/
theorem image_SAT_mem_PWithOracle_image_SharpSATExact :
    encCNF '' SAT ∈ PWithOracle (encSharpSATTarget '' SharpSATExact) encBits := by
  have hco : (encCNF '' SAT)ᶜ ∈ CeqP encBits :=
    coNP_subset_CeqP (by simpa only [mem_coNP, compl_compl] using image_SAT_mem_NP)
  obtain ⟨f, hf, hf_iff⟩ := SharpSATExact_ceqPComplete.2 encBits _ hco
  have hred : PolyTimeReducible encBits encBits (encCNF '' SAT)ᶜ
      (encSharpSATTarget '' SharpSATExact) :=
    ⟨fun w => encSharpSATTarget (f w), hf.encoding_comp, fun w =>
      (hf_iff w).trans encSharpSATTarget.injective.mem_set_image.symm⟩
  have hmem : (encCNF '' SAT)ᶜ ∈ PWithOracle (encSharpSATTarget '' SharpSATExact) encBits :=
    hred.mem_PWithOracle (mem_PWithOracle_self _)
  simpa only [compl_compl] using compl_mem_PWithOracle hmem

/-- **`S₂P ⊆ ZPP^{C₌P}`** (via Cai's `S₂P ⊆ ZPP^{SAT}` [Cai2007] and `SAT ∈ P^{C₌P}`). -/
theorem S2P_subset_ZPPWithOracle_image_SharpSATExact {α : Type} (enc : α ↪ List Bool) :
    S2P enc ⊆ ZPPWithOracle (encSharpSATTarget '' SharpSATExact) enc :=
  (S2P_subset_ZPPWithOracle_image_SAT enc).trans
    (ZPPWithOracle_subset_of_mem_PWithOracle image_SAT_mem_PWithOracle_image_SharpSATExact enc)

/-! ### 4. Köbler–Watanabe / Cai collapse (`NP ⊆ P/poly → PH = ZPP^NP`) -/

/-- **Köbler–Watanabe / Cai collapse (`SAT ∈ P/poly ⇒ PH = ZPP^NP`)**
([KoeblerWatanabe1998], [Cai2007]): if `SAT` has polynomial-size Boolean circuits, then the
polynomial hierarchy collapses to `ZPP^NP` for every instance encoding `enc`. -/
theorem PH_eq_ZPPNP_of_SAT {α : Type} {enc : α ↪ List Bool} (hSAT : SAT ∈ PPolyOn encCNF) :
    PH enc = ZPPNP enc :=
  Set.Subset.antisymm
    ((PH_eq_S2P_of_SAT hSAT).le.trans (S2P_subset_ZPPNP enc))
    ((ZPPNP_subset_SigmaP_two_inter_PiP_two enc).trans
      (Set.inter_subset_left.trans (SigmaP_subset_PH 2)))

/-- **Köbler–Watanabe / Cai collapse (`NP ⊆ P/poly ⇒ PH = ZPP^NP`)**
([KoeblerWatanabe1998], [Cai2007]). -/
theorem PH_eq_ZPPNP_of_NP_subset_PPoly {α : Type} {enc : α ↪ List Bool}
    (hNP : NP encBits ⊆ PPolyOn encBits) : PH enc = ZPPNP enc :=
  PH_eq_ZPPNP_of_SAT (NP_subset_PPolyOn_iff_SAT.mp hNP)

end Cslib.Complexity
