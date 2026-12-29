/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomonLayout.Basic
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
import Batteries.Data.Vector.Lemmas

/-!
# Executable systematic words with consecutive power checks

These are original applications of direct recovery and mixed correction. Distinct
nonzero locators suffice for the consecutive checks. When all locators are `N`th roots
of unity, the encoder also agrees with the evaluation Reed–Solomon code.
Use the first positions for known zeros followed by message symbols. Solve the remaining
checks by marking every parity position. To decode, pad the received word, mark the
punctures, correct a full word and check the candidate by encoding its message again.

## Main definitions

* `Cslib.Code.ReedSolomonLayout.encodeVectorAt`: executable systematic encoder via direct
  parity recovery.
* `Cslib.Code.ReedSolomonLayout.encodeVectorAtImpl`: compiled backend for
  `Cslib.Code.ReedSolomonLayout.encodeVectorAt` using prefix and suffix products over the
  parity locators.

## Main results

* `Cslib.Code.ReedSolomonLayout.encodeVectorAt_eq_encodeVectorAtImpl`: unconditional
  `@[csimp]` replacement of `Cslib.Code.ReedSolomonLayout.encodeVectorAt` by
  `Cslib.Code.ReedSolomonLayout.encodeVectorAtImpl`.
-/

public section

namespace Cslib.Code.ReedSolomonLayout

open Finset BerlekampMasseyBCHForney

variable {N k n : ℕ} (p : ReedSolomonLayout N k n) {F : Type*} [Field F]

private def info : ReedSolomonLayout N k k := ⟨p.parity, p.fits, le_rfl, Nat.le_add_right _ _⟩

/-- Solve for every parity position and transmit only the selected part. -/
def encodeVectorAt (x : Fin N → F) (m : Fin k → F) : Vector F n :=
  let parity := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  Vector.ofFn (p.project (recoverOn x x parity (p.info.pad m)))

variable {x : Fin N → F}

/-- The transmitted message survives independently of the choice of evaluation points. -/
theorem encodeVectorAt_systematic (x : Fin N → F) (m : Fin k → F) :
    (p.encodeVectorAt x m).get ∘ Fin.castLE p.data_le = m := by
  rw [encodeVectorAt, funext (Vector.get_ofFn _)]
  funext i
  have hi : p.zeros + i.val < N - p.parity := by
    have := p.fits
    unfold zeros
    omega
  simp only [Function.comp_apply, project, recoverOn, mem_compl, mem_filter, mem_univ,
    Fin.val_castLE, Fin.val_natAdd, hi, and_self, not_true_eq_false, ↓reduceIte]
  exact congrFun (p.info.project_pad m) i

private def fillPrefix {F : Type*} [Sub F] [Mul F] {par outPar : ℕ} (hle : outPar ≤ par)
    (u : Vector F par) (y : F) (r : ℕ) (cur : F) (pref : Vector F outPar) :
    Vector F outPar :=
  if h : r < outPar then
    fillPrefix hle u y (r + 1) (cur * (y - u[r]'(Nat.lt_of_lt_of_le h hle))) (pref.set r cur)
  else pref
termination_by outPar - r

private def prodSubExcept {F : Type*} [Sub F] [Mul F] {par : ℕ} (u : Vector F par) (y : F)
    (skip s : ℕ) (acc : F) : F :=
  if h : s < par then
    prodSubExcept u y skip (s + 1) (if s = skip then acc else acc * (y - u[s]))
  else acc
termination_by par - s

private def addSuffix {F : Type*} [Add F] [Sub F] [Mul F] {par outPar : ℕ} (hle : outPar ≤ par)
    (u : Vector F par) (pref : Vector F outPar) (y c : F) :
    (r : ℕ) → r ≤ outPar → F → Vector F outPar → Vector F outPar
  | 0, _, _, acc => acc
  | r + 1, hr, suff, acc =>
    have h1 : r < outPar := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr
    let acc' := acc.set r (acc[r] + c * (pref[r] * suff))
    addSuffix hle u pref y c r (Nat.le_of_lt h1)
      ((y - u[r]'(Nat.lt_of_lt_of_le h1 hle)) * suff) acc'

private def addTerms {F : Type*} [Add F] [Sub F] [Mul F] (one : F) {N k par outPar : ℕ}
    (hle : outPar ≤ par) (zeros : ℕ) (hzk : zeros + k ≤ N)
    (x : Fin N → F) (msg : Vector F k) (u : Vector F par)
    (j : ℕ) (acc pref : Vector F outPar) : Vector F outPar :=
  if hj : j < k then
    let xj := x ⟨zeros + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj zeros) hzk⟩
    let pref' := fillPrefix hle u xj 0 one pref
    addTerms one hle zeros hzk x msg u (j + 1)
      (addSuffix hle u pref' xj (msg[j] * xj) outPar le_rfl
        (prodSubExcept u xj par outPar one) acc) pref'
  else acc
termination_by k - j

private def assembleOutput {F : Type*} [Sub F] [Mul F] [Neg F] [Div F] (one : F)
    {k n par : ℕ} (hle : n - k ≤ par)
    (msg : Vector F k) (u : Vector F par) (acc : Vector F (n - k)) : Vector F n :=
  Vector.ofFn fun idx : Fin n =>
    if h : idx.val < k then
      msg[idx.val]
    else
      let r := idx.val - k
      have hr : r < n - k := Nat.sub_lt_sub_right (Nat.le_of_not_lt h) idx.isLt
      let ur := u[r]'(Nat.lt_of_lt_of_le hr hle)
      Neg.neg (acc[r]'hr / (ur * prodSubExcept u ur r 0 one))

/-- Compiled backend for `encodeVectorAt`. When `k < n`, precomputes the `p.parity` parity
locators once, accumulates the `n - k` transmitted parity numerators via prefix/suffix products
without divisions inside the message loop, and computes each transmitted parity denominator once,
performing `O(k * p.parity + (n - k) * p.parity)` field additions, subtractions, and
multiplications, `n - k` field divisions and negations, and `k + p.parity` evaluations of `x` plus
`k` evaluations of `m` (actual runtime also depends on the `[Field F]` representation and the cost
of evaluating `x` and `m`; when `k = n`, only `k` evaluations of `m` are performed). -/
def encodeVectorAtImpl (x : Fin N → F) (m : Fin k → F) : Vector F n :=
  if hkn : k = n then
    (Vector.ofFn m).cast hkn
  else
    let msg := Vector.ofFn m
    let par := p.parity
    let base := N - par
    have hpar : par ≤ N := Nat.le_trans (Nat.le_add_left par k) p.fits
    have hbp : base + par = N := Nat.sub_add_cancel hpar
    have hle : n - k ≤ par := Nat.sub_le_of_le_add (Nat.add_comm k par ▸ p.sent_le)
    have hzk : p.zeros + k ≤ N :=
      Nat.le_trans (Nat.add_le_add_left p.data_le p.zeros) p.length_le
    let u := Vector.ofFn fun s : Fin par =>
      x ⟨base + s.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left s.isLt base) hbp⟩
    let acc := addTerms (1 : F) hle p.zeros hzk x msg u 0
      (Vector.replicate (n - k) (0 : F)) (Vector.replicate (n - k) (1 : F))
    assembleOutput (1 : F) hle msg u acc

private theorem fillPrefix_getElem {par outPar : ℕ} (hle : outPar ≤ par)
    (u : Vector F par) (y : F) (r : ℕ) (cur : F) (pref : Vector F outPar)
    (i : ℕ) (hi : i < outPar) :
    (fillPrefix hle u y r cur pref)[i] =
      if r ≤ i then cur * ∏ s ∈ Ico r i, (y - u[s]?.getD 0) else pref[i] := by
  fun_induction fillPrefix with
  | case1 r cur pref h ih =>
    rw [ih, Vector.getElem_set]
    rcases lt_trichotomy r i with hlt | rfl | hgt
    · rw [ite_eq_left (Nat.succ_le_of_lt hlt), ite_eq_left hlt.le, prod_eq_prod_Ico_succ_bot hlt,
        Vector.getElem?_eq_getElem (by omega), Option.getD_some, mul_assoc]
    · simp
    · simp [hgt.ne', hgt.not_ge, Nat.not_le.mpr (Nat.lt_succ_of_lt hgt)]
  | case2 r cur pref h => rw [ite_eq_right (by omega)]

private theorem prodSubExcept_eq {par : ℕ} (u : Vector F par) (y : F)
    (skip s : ℕ) (acc : F) :
    prodSubExcept u y skip s acc =
      acc * ∏ t ∈ (Ico s par).erase skip, (y - u[t]?.getD 0) := by
  fun_induction prodSubExcept with
  | case1 s acc h ih =>
    have hIco : Ico s par = insert s (Ico (s + 1) par) := (insert_Ico_succ_left_eq_Ico h).symm
    rcases eq_or_ne s skip with rfl | hs
    · simpa [hIco, erase_insert, erase_eq_of_notMem] using ih
    · simpa [hs, hIco, erase_insert_of_ne hs, prod_insert, h, mul_assoc] using ih
  | case2 s acc h => rw [Ico_eq_empty (by omega), erase_empty, prod_empty, mul_one]

private theorem addSuffix_getElem {par outPar : ℕ} (hle : outPar ≤ par)
    (u : Vector F par) (pref : Vector F outPar) (y c : F)
    (r : ℕ) (hr : r ≤ outPar) (suff : F) (acc : Vector F outPar)
    (i : ℕ) (hi : i < outPar) :
    (addSuffix hle u pref y c r hr suff acc)[i] =
      if i < r then
        acc[i] + c * (pref[i] * (∏ s ∈ Ico (i + 1) r, (y - u[s]?.getD 0)) * suff)
      else acc[i] := by
  induction r generalizing suff acc with
  | zero => simp [addSuffix]
  | succ r ih =>
    rw [addSuffix, ih, Vector.getElem_set]
    rcases lt_trichotomy i r with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_right hlt.ne',
        prod_Ico_succ_top hlt, Vector.getElem?_eq_getElem (by omega), Option.getD_some]
      ring
    · simp
    · simp [hgt.ne, hgt.not_gt, Nat.not_lt.mpr (Nat.succ_le_of_lt hgt)]

private theorem addTerms_getElem {N k par outPar : ℕ} (hle : outPar ≤ par)
    (zeros : ℕ) (hzk : zeros + k ≤ N) (x : Fin N → F) (msg : Vector F k) (u : Vector F par)
    (j : ℕ) (acc pref : Vector F outPar) (i : ℕ) (hi : i < outPar) :
    (addTerms (1 : F) hle zeros hzk x msg u j acc pref)[i] =
      acc[i] + ∑ t ∈ Ico j k,
        let xt := if ht : t < k then x ⟨zeros + t, by omega⟩ else 0
        (msg[t]?.getD 0 * xt) * ∏ s ∈ (range par).erase i, (xt - u[s]?.getD 0) := by
  fun_induction addTerms with
  | case1 j acc pref hj xj pref' ih =>
    rw [ih]
    dsimp only [xj, pref']
    rw [addSuffix_getElem, ite_eq_left hi, fillPrefix_getElem, ite_eq_left (Nat.zero_le _),
      prodSubExcept_eq, erase_eq_of_notMem (by simp), one_mul, one_mul, Nat.Ico_zero_eq_range,
      mul_assoc (∏ s ∈ range i, _), prod_Ico_consecutive _ (by omega) hle,
      ← prod_union (disjoint_left.mpr fun s h1 h2 => by grind),
      show range i ∪ Ico (i + 1) par = (range par).erase i from Finset.ext fun s => by grind,
      sum_eq_sum_Ico_succ_bot hj, dite_eq_left hj, Vector.getElem?_eq_getElem hj,
      Option.getD_some, add_assoc]
  | case2 j acc pref hj => rw [Ico_eq_empty (by omega), sum_empty, add_zero]

/-- Unconditional `@[csimp]` replacement of `encodeVectorAt` by `encodeVectorAtImpl`. -/
@[csimp] theorem encodeVectorAt_eq_encodeVectorAtImpl :
    @encodeVectorAt = @encodeVectorAtImpl := by
  funext N k n p F _ x m
  ext i hi
  by_cases hik : i < k
  · simp only [encodeVectorAtImpl, assembleOutput]
    split_ifs <;>
      simpa [hik, Vector.get_eq_getElem] using congrFun (p.encodeVectorAt_systematic x m) ⟨i, hik⟩
  · set U := (univ.filter fun a : Fin N => a.val < N - p.parity)ᶜ
    have ⟨hfits, hsent⟩ := And.intro p.fits p.sent_le
    have hkn : k ≠ n := by omega
    have hzk : p.zeros + k = N - p.parity := by
      rw [zeros, Nat.add_comm k, ← Nat.sub_sub, Nat.sub_add_cancel (Nat.le_sub_of_add_le hfits)]
    set r := i - k
    let idx : Fin N := ⟨N - p.parity + r, by omega⟩
    have hpos : Fin.castLE p.length_le (Fin.natAdd p.zeros ⟨i, hi⟩) = idx := Fin.ext (by grind)
    have hU (a : Fin N) : a ∈ U ↔ N - p.parity ≤ a.val := by simp [U]
    have hiz : p.info.zeros = p.zeros := rfl
    have hpad0 : p.info.pad m idx = 0 :=
      dite_eq_right fun h => Nat.not_lt.mpr (hzk ▸ Nat.le_add_right _ _) h.2
    let u : Vector F p.parity := Vector.ofFn fun t => x ⟨N - p.parity + t.val, by omega⟩
    have hprod (y : F) :
        ∏ a ∈ U.erase idx, (y - x a) = ∏ s ∈ (range p.parity).erase r, (y - u[s]?.getD 0) :=
      (prod_bij (i := fun s hs => (⟨N - p.parity + s, by grind⟩ : Fin N))
        (fun s hs => mem_erase.mpr
          ⟨fun h => (mem_erase.mp hs).1 (Nat.add_left_cancel (congrArg Fin.val h)),
            (hU _).mpr (Nat.le_add_right _ _)⟩)
        (fun _ _ _ _ h => Nat.add_left_cancel (congrArg Fin.val h))
        (fun a ha => by
          have hge := (hU a).mp (mem_erase.mp ha).2
          exact ⟨a.val - (N - p.parity), mem_erase.mpr ⟨fun h => (mem_erase.mp ha).1
            (Fin.ext ((Nat.add_sub_of_le hge).symm.trans (congrArg _ h))),
            mem_range.mpr (by omega)⟩, Fin.ext (Nat.add_sub_of_le hge)⟩)
        (fun s hs => by simp [u, mem_range.mp (mem_erase.mp hs).2])).symm
    have hsum : ∑ j : Fin N, p.info.pad m j * (x j * ∏ a ∈ U.erase idx, (x j - x a)) =
        ∑ t ∈ range k,
          let xt := if ht : t < k then x ⟨p.zeros + t, by omega⟩ else 0
          ((Vector.ofFn m)[t]?.getD 0 * xt) * ∏ s ∈ (range p.parity).erase r, (xt - u[s]?.getD 0) :=
      (sum_bij_ne_zero (i := fun t ht _ => (⟨p.zeros + t, by grind⟩ : Fin N))
        (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ h => Nat.add_left_cancel (congrArg Fin.val h))
        (fun j _ hj => by
          have hmem : p.zeros ≤ j.val ∧ j.val < p.zeros + k :=
            by_contra fun h0 => hj (by simp [pad_apply, hiz, h0])
          exact ⟨j.val - p.zeros, mem_range.mpr (by omega), fun h => hj (by
            simpa [pad_apply, hiz, hmem, show j.val - p.zeros < k by omega,
              Nat.add_sub_of_le hmem.1, mul_assoc, hprod] using h),
            Fin.ext (Nat.add_sub_of_le hmem.1)⟩)
        (fun t ht _ => by simp [pad_apply, hiz, mem_range.mp ht, mul_assoc, hprod])).symm
    simp only [encodeVectorAt, encodeVectorAtImpl, hkn, ↓reduceDIte, assembleOutput, hik,
      Vector.getElem_ofFn, project, Function.comp_apply, hpos, recoverOn, addTerms_getElem,
      Vector.getElem_replicate, zero_add, Nat.Ico_zero_eq_range, prodSubExcept_eq, one_mul]
    change (if idx ∈ U then p.info.pad m idx - _ else _) = _
    rw [ite_eq_left ((hU idx).mpr (Nat.le_add_right _ _)), hpad0, zero_sub, hsum, hprod (x idx)]

variable (hi : Function.Injective x) (hx : ∀ i, x i ^ N = 1)

private theorem card_parityPositions :
    ((univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ : Finset (Fin N)).card = p.parity := by
  have := p.fits
  rw [card_compl, Fintype.card_fin, Fin.card_filter_val_lt]
  omega

/-- A full word with the prescribed prefix, message and consecutive power checks
determines the transmitted vector. Only the parity positions need distinct nonzero
locators. The locators need not be roots of unity. -/
theorem encodeVectorAt_eq_of_syndromes
    (hinj : Set.InjOn x {i | N - p.parity ≤ i.val})
    (hne : ∀ i, N - p.parity ≤ i.val → x i ≠ 0) (m : Fin k → F) {c : Fin N → F}
    (hc : ∀ j < p.parity, ∑ i, c i * x i ^ (1 + j) = 0)
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) (hs : p.project c ∘ Fin.castLE p.data_le = m) :
    (p.encodeVectorAt x m).get = p.project c := by
  let U := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  rw [encodeVectorAt, funext (Vector.get_ofFn _)]
  apply congrArg p.project
  have mem (i : Fin N) : i ∈ U → N - p.parity ≤ i.val := by
    simp [U]
  apply recoverOn_eq (U := U) (fun i h => hne i (mem i h))
    (hinj.mono fun i h => mem i h)
  · intro j hj
    simpa only [Pi.mul_apply, pow_add, pow_one, mul_assoc] using
      hc j (hj.trans_eq p.card_parityPositions)
  · intro i h
    rw [mem_compl, mem_filter]
    rintro ⟨_, hlt⟩
    apply h
    change p.info.project c = m at hs
    rw [← hs, pad_eq_extend, p.info.restore_project hz]
    have hn : i.val < p.info.zeros + k := by
      change i.val < N - (k + p.parity) + k
      have := p.fits
      omega
    exact extend_emb (Fin.castLEEmb p.info.length_le) _ ⟨i.val, hn⟩

include hi hx in
/-- Any evaluation word with the prescribed zero prefix and message yields exactly
the transmitted vector computed by direct parity recovery. -/
theorem encodeVectorAt_eq (m : Fin k → F) {c : Fin N → F}
    (hc : c ∈ reedSolomon x (N - p.parity))
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) (hs : p.project c ∘ Fin.castLE p.data_le = m) :
    (p.encodeVectorAt x m).get = p.project c :=
  p.encodeVectorAt_eq_of_syndromes hi.injOn
    (fun i _ => ne_zero_pow (Nat.zero_lt_of_lt i.isLt).ne' ((hx i).trans_ne one_ne_zero)) m
    ((mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hx _).mp hc) hz hs

variable [DecidableEq F] (hne : ∀ i, x i ≠ 0)

/-- Correct the restored word and retain the transmitted interval. -/
def candidateVectorAt (x : Fin N → F) (E : Finset (Fin n)) (w : Fin n → F) : Vector F n :=
  let padded := Vector.ofFn (p.pad w)
  let result := mixedCandidate x 1 p.parity (p.erasures E) padded.get
  Vector.ofFn (p.project result.get)

include hi hne in
/-- Recover the transmitted word throughout the mixed radius. -/
theorem candidateVectorAt_eq (m : Fin k → F) {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w (p.encodeVectorAt x m).get).card + E.card ≤ n - k) :
    (p.candidateVectorAt x E w).get = (p.encodeVectorAt x m).get := by
  let U := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  let c := recoverOn x x U (p.info.pad m)
  have hz (i : Fin N) (h : i.val < p.zeros) : c i = 0 := by
    have hi : i ∉ U := notMem_compl.mpr (mem_filter.mpr ⟨mem_univ _, by unfold zeros at h; omega⟩)
    rw [show c i = p.info.pad m i from ite_eq_right hi, pad_apply,
      dite_eq_right (fun a => h.not_ge a.1)]
  have hc (j : ℕ) (hj : j < p.parity) : ∑ i, c i * x i ^ (1 + j) = 0 := by
    simpa only [c, Pi.mul_apply, pow_add, pow_one, mul_assoc] using
      sum_recoverOn_mul_pow_eq_zero (U := U) (fun i _ => hne i) hi.injOn (p.info.pad m) j
        (hj.trans_eq p.card_parityPositions.symm)
  rw [encodeVectorAt, funext (Vector.get_ofFn _)] at budget ⊢
  have eq := mixedCandidate_eq hne hi hc ((p.budget_pad_iff E w hz).mpr budget)
  dsimp only [candidateVectorAt]
  rw [funext (Vector.get_ofFn _), funext (Vector.get_ofFn _), eq, funext (Vector.get_ofFn _)]

/-- Return the systematic message only when its re-encoding is inside the
transmitted mixed radius. Erased received symbols are ignored in this test. -/
def decodeVectorAt (x : Fin N → F) (E : Finset (Fin n)) (w : Fin n → F) : Option (Fin k → F) :=
  let corrected := p.candidateVectorAt x E w
  let m := corrected.get ∘ Fin.castLE p.data_le
  let c := p.encodeVectorAt x m
  if 2 * (disagreementsOutside E w c.get).card + E.card ≤ n - k then some m else none

include hi hne in
/-- Exact acceptance for every received word, including rejection when no
message fits the errors-and-erasures budget. -/
theorem decodeVectorAt_eq_some_iff (E : Finset (Fin n)) (w : Fin n → F) (m : Fin k → F) :
    p.decodeVectorAt x E w = some m ↔
      2 * (disagreementsOutside E w (p.encodeVectorAt x m).get).card + E.card ≤ n - k := by
  dsimp only [decodeVectorAt]
  constructor
  · intro h
    split at h
    · exact Option.some.inj h ▸ ‹_ ≤ n - k›
    · contradiction
  · intro h
    rw [p.candidateVectorAt_eq hi hne m h, p.encodeVectorAt_systematic x, ite_eq_left h]

end Cslib.Code.ReedSolomonLayout
