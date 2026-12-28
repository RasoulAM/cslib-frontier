/-
Copyright (c) 2026 Cslib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Frontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CorrelationRobust
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Basic
public import CslibFrontier.Crypto.Protocols.VOLE.PCG

/-!
# Role-Swapped Subfield-VOLE Bridge and Correlation-Robust Hashed Random OT

Connects binary-string shared-offset correlated OT (`COTCorrelation (BitString κ) k`) to
subfield VOLE (`Cslib.Crypto.Protocols.VOLE.VOLECorrelation (BitString κ) k`) and lifts
`Cslib.Crypto.Protocols.VOLE.silentROT_idealVOLE_sender_indistinguishable` directly (with zero
proof duplication) to prove sender privacy of correlation-robustly hashed random OT from `F_COT`:

* **Role swap (`cotToVOLE`, `cotToVOLE_valid_iff`):**
  - **COT Sender = VOLE Receiver:** `(delta, zeroPad)` maps to `(delta, w)`.
  - **COT Receiver = VOLE Sender:** `(choice, chosenPad)` maps to `(u, v)` with subfield vector
    `u j = fun _ => choice j ∈ {0, 1} ⊆ BitString κ`.
  Over `BitString κ` (characteristic 2, `x + x = 0`), the VOLE IT-MAC invariant
  `w j = u j * delta + v j` is logically equivalent to `chosenPad j = senderPair c j (choice j)`.
* **Explicit unhashed-vs-hashed distinction:**
  - *Unhashed:* `cotIdealDist_ne_randomOTDist` (in `CorrelatedOT.Basic`) and
    `cotUnhashed_unchosen_add_chosen` show that unhashed COT pads satisfy the global linear
    relation `unchosenPad j + chosenPad j = delta` across every coordinate `j`, so the unchosen
    pads are linearly correlated rather than independent uniform strings.
  - *Hashed:* `cotHashedSender`, `cotHashedReceiver`, `cotHashedUnchosen`, and
    `cotHashedIdealReceiverView` apply a correlation-robust hash `hash : List Bool → Bool`
    ([IshaiKilianNissimPetrank2003], §5, Definition 1, p. 157;
    [BoyleCouteauGilboaIshaiKohlScholl2019], §5.2, Fig. 4). `cotHashToROT_correct` proves
    receiver recovery, and `cotHashToROT_idealCOT_sender_indistinguishable` delegates directly to
    `VOLE.silentROT_idealVOLE_sender_indistinguishable` via `cotIdealDist_receiver_view_law`.

## Scope

Inherits the documented scope of `VOLE.silentROT_idealVOLE_sender_indistinguishable` (`#5293`,
`#13167`): correlations are drawn from the ideal `cotIdealDist (BitString n) (m n)` distribution
and hashed with one-bit `Cslib.Crypto.CorrelationRobust hash` rather than `λ`-bit
`𝔽₂`-correlation robustness.

## Main definitions

* `Cslib.Crypto.Protocols.OT.cotToVOLE`: role-swapped bridge from `COTCorrelation (BitString κ) k`
  (COT sender = VOLE receiver, COT receiver = VOLE sender) to subfield
  `VOLECorrelation (BitString κ) k`.
* `Cslib.Crypto.Protocols.OT.cotHashedSender`, `Cslib.Crypto.Protocols.OT.cotHashedReceiver`,
  `Cslib.Crypto.Protocols.OT.cotHashedUnchosen`,
  `Cslib.Crypto.Protocols.OT.cotHashedIdealReceiverView`: hashed random-OT pad projections and the
  encoded ideal-COT receiver-view-plus-hashed-unchosen-pads experiment.

## Main results

* `Cslib.Crypto.Protocols.OT.cotToVOLE_valid_iff`: validity equivalence across the role-swapped
  COT/VOLE bridge.
* `Cslib.Crypto.Protocols.OT.cotUnhashed_unchosen_add_chosen`: exact linear correlation invariant
  `c.unchosenPad j + c.chosenPad j = c.delta` for unhashed binary-string COT.
* `Cslib.Crypto.Protocols.OT.cotHashToROT_correct`: correctness of hashed random OT derived from
  any valid `COTCorrelation (BitString κ) k`.
* `Cslib.Crypto.Protocols.OT.cotHashToROT_idealCOT_sender_indistinguishable`: computational
  indistinguishability of `cotHashedIdealReceiverView hash m` from `VOLE.silentROTIdealView m`
  under `Cslib.Crypto.CorrelationRobust hash`, proved directly via
  `VOLE.silentROT_idealVOLE_sender_indistinguishable`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §5.2, Fig. 4 (full version HAL `hal-03373123v1`).
* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], CRYPTO 2003, §5 (Definition 1, p. 157).
-/

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability

public section

/-! ### Role-swapped subfield-VOLE bridge -/

/-- Role-swapped bridge from `COTCorrelation (BitString κ) k` to subfield
`VOLE.VOLECorrelation (BitString κ) k`.

**Role swap:** the COT sender `(delta, zeroPad)` becomes the VOLE receiver `(delta, w)`, while
the COT receiver `(choice, chosenPad)` becomes the VOLE sender `(u, v)` with constant-bit subfield
vector `u j _ := choice j`. -/
@[expose] def cotToVOLE {κ k : ℕ} (c : COTCorrelation (BitString κ) k) :
    Cslib.Crypto.Protocols.VOLE.VOLECorrelation (BitString κ) k where
  u j _ := c.choice j
  v := c.chosenPad
  delta := c.delta
  w := c.zeroPad

/-- Validity of `cotToVOLE c` as a subfield VOLE correlation is equivalent to `c.Valid` as a
binary-string correlated OT correlation. -/
theorem cotToVOLE_valid_iff {κ k : ℕ} (c : COTCorrelation (BitString κ) k) :
    (cotToVOLE c).Valid ↔ c.Valid := by
  have hzero : (fun _ : Fin κ => false) = (0 : BitString κ) := rfl
  have hone : (fun _ : Fin κ => true) = (1 : BitString κ) := rfl
  refine forall_congr' fun j => ?_
  cases h : c.choice j
  · simp [cotToVOLE, COTCorrelation.senderPair, h, hzero, eq_comm]
  · simp only [cotToVOLE, COTCorrelation.senderPair, h, ↓reduceIte, hone, one_mul]
    rw [← add_right_inj (c.delta), ← add_assoc, BitString.add_self, zero_add,
      add_comm (c.delta) (c.zeroPad j)]
    exact eq_comm

/-- **Unhashed linear correlation invariant:** in any valid binary-string COT correlation, the
receiver's chosen pad and the sender's unchosen pad sum to the shared global offset `c.delta` at
every coordinate `j` (contrasting with hashed random OT in
`cotHashToROT_idealCOT_sender_indistinguishable`, where correlation-robust hashing breaks this
linear relation). -/
theorem cotUnhashed_unchosen_add_chosen {κ k : ℕ} {c : COTCorrelation (BitString κ) k}
    (hc : c.Valid) (j : Fin k) :
    c.unchosenPad j + c.chosenPad j = c.delta := by
  rw [hc j]
  cases h : c.choice j
  · simp only [COTCorrelation.unchosenPad, COTCorrelation.senderPair, h, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [add_right_comm, BitString.add_self, zero_add]
  · simp only [COTCorrelation.unchosenPad, COTCorrelation.senderPair, h, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact BitString.add_cancel_left _ _

/-! ### Correlation-robust hash conversion to random OT -/

/-- Hashed random-OT sender pad pairs `(H j (zeroPad j), H j (zeroPad j + delta))`, delegating
directly through `VOLE.silentROTSender` via the role-swapped bridge `cotToVOLE`. -/
@[expose] def cotHashedSender {κ k : ℕ} {L : Type} (H : Fin k → BitString κ → L)
    (c : COTCorrelation (BitString κ) k) : Fin k → L × L :=
  Cslib.Crypto.Protocols.VOLE.silentROTSender H (cotToVOLE c)

/-- Hashed random-OT receiver pad `H j (chosenPad j)`, delegating directly through
`VOLE.silentROTReceiver` via `cotToVOLE`. -/
@[expose] def cotHashedReceiver {κ k : ℕ} {L : Type} (H : Fin k → BitString κ → L)
    (c : COTCorrelation (BitString κ) k) : Fin k → L :=
  Cslib.Crypto.Protocols.VOLE.silentROTReceiver H (cotToVOLE c)

/-- The sender's hashed unchosen pad `H j (c.unchosenPad j)` at each coordinate `j`. -/
@[expose] def cotHashedUnchosen {κ k : ℕ} {L : Type} (H : Fin k → BitString κ → L)
    (c : COTCorrelation (BitString κ) k) : Fin k → L :=
  fun j => H j (c.unchosenPad j)

/-- Correctness of correlation-robustly hashed random OT derived from any valid binary-string COT
correlation: the receiver's hashed pad matches the sender's hashed pad indexed by `c.choice j`. -/
theorem cotHashToROT_correct {κ k : ℕ} {L : Type} (H : Fin k → BitString κ → L)
    {c : COTCorrelation (BitString κ) k} (hc : c.Valid) (j : Fin k) :
    cotHashedReceiver H c j =
      if c.choice j then (cotHashedSender H c j).2 else (cotHashedSender H c j).1 := by
  simp only [cotHashedReceiver, cotHashedSender, Cslib.Crypto.Protocols.VOLE.silentROTReceiver,
    Cslib.Crypto.Protocols.VOLE.silentROTSender, cotToVOLE, hc j, COTCorrelation.senderPair]
  cases c.choice j <;> rfl

/-- Encoded receiver view `(choice, chosenPad)` together with the sender's correlation-robustly
hashed unchosen pads under `cotIdealDist (BitString n) (m n)`, matching the bit-list layout of
`VOLE.silentROTOfIdealVOLEView` and `VOLE.silentROTIdealView`. -/
@[expose] noncomputable def cotHashedIdealReceiverView (hash : List Bool → Bool) (m : ℕ → ℕ)
    (n : ℕ) : PMF (List Bool) :=
  (cotIdealDist (BitString n) (m n)).map fun c =>
    List.ofFn c.choice ++ CorrelationRobust.inputsWord n (m n) c.chosenPad ++
      List.ofFn (cotHashedUnchosen (CorrelationRobust.atLevel hash n (m n)) c)

/-- Under the receiver-view parameterization, `cotToVOLE` agrees with `VOLE.voleSample`. -/
private theorem cotToVOLE_of_receiverView {κ k : ℕ} (choice : Fin k → Bool)
    (chosenPad : Fin k → BitString κ) (delta : BitString κ) :
    cotToVOLE
        ⟨delta, fun j => chosenPad j - (if choice j then delta else 0), choice, chosenPad⟩ =
      Cslib.Crypto.Protocols.VOLE.voleSample (fun j _ => choice j) chosenPad delta := by
  refine Cslib.Crypto.Protocols.VOLE.VOLECorrelation.ext rfl rfl rfl
    (funext fun j => funext fun i => ?_)
  simp only [cotToVOLE, Cslib.Crypto.Protocols.VOLE.voleSample]
  cases choice j <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
      Pi.mul_apply, Pi.zero_apply] <;>
    cases chosenPad j i <;> cases delta i <;> rfl

/-- For every valid binary-string COT correlation, `cotHashedUnchosen H c` coincides with
`VOLE.silentROTUnchosen H (cotToVOLE c)`. -/
private theorem cotHashedUnchosen_eq_silentROTUnchosen {κ k : ℕ} {L : Type}
    (H : Fin k → BitString κ → L) {c : COTCorrelation (BitString κ) k} (hc : c.Valid) :
    cotHashedUnchosen H c = Cslib.Crypto.Protocols.VOLE.silentROTUnchosen H (cotToVOLE c) := by
  funext j
  rw [Cslib.Crypto.Protocols.VOLE.silentROTUnchosen_eq H ((cotToVOLE_valid_iff c).mpr hc)
    (fun m => by
      simp only [cotToVOLE]
      cases c.choice m
      · exact Or.inl rfl
      · exact Or.inr rfl) j]
  simp only [cotHashedUnchosen, cotToVOLE]
  congr 1
  rw [← cotUnhashed_unchosen_add_chosen hc j, add_comm (c.unchosenPad j), ← add_assoc,
    BitString.add_self, zero_add]

/-- Exact distributional identity between `cotHashedIdealReceiverView hash m n` and
`VOLE.silentROTOfIdealVOLEView hash m n`. -/
private theorem cotHashedIdealReceiverView_eq_silentROTOfIdealVOLEView (hash : List Bool → Bool)
    (m : ℕ → ℕ) (n : ℕ) :
    cotHashedIdealReceiverView hash m n =
      Cslib.Crypto.Protocols.VOLE.silentROTOfIdealVOLEView hash m n := by
  rw [cotHashedIdealReceiverView, Cslib.Crypto.Protocols.VOLE.silentROTOfIdealVOLEView,
    cotIdealDist_receiver_view_law]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  refine congrArg (PMF.bind _) (funext fun chosenPad => ?_)
  refine congrArg (fun f => PMF.map f _) (funext fun delta => ?_)
  have hc :
      (⟨delta, fun j => chosenPad j - (if choice j then delta else 0), choice, chosenPad⟩ :
        COTCorrelation (BitString n) (m n)).Valid :=
    (cotToVOLE_valid_iff _).mp
      (cotToVOLE_of_receiverView choice chosenPad delta ▸
        Cslib.Crypto.Protocols.VOLE.valid_voleSample _ _ _)
  rw [cotHashedUnchosen_eq_silentROTUnchosen _ hc, cotToVOLE_of_receiverView]

/-- Ideal-`F_COT` step toward [BoyleCouteauGilboaIshaiKohlScholl2019], Theorem 26 (not the full
cited Theorem 26; `#5293`, `#13167`). For any correlation-robust hash `hash` and polynomially
bounded batch size `m`, the receiver's view together with the sender's hashed unchosen pads
(`cotHashedIdealReceiverView hash m`) is computationally indistinguishable from independent
uniform bits (`VOLE.silentROTIdealView m`), delegating directly to
`VOLE.silentROT_idealVOLE_sender_indistinguishable`.

Open gaps relative to Theorem 26 (`#5293`, `#13167`): correlations are drawn from the ideal
`cotIdealDist (BitString n) (m n)` distribution rather than a concrete PCG/COT realization, and
one-bit `Cslib.Crypto.CorrelationRobust hash` ([IshaiKilianNissimPetrank2003], Definition 1) is
used rather than `λ`-bit `𝔽₂`-correlation robustness (Definition 25). -/
theorem cotHashToROT_idealCOT_sender_indistinguishable {hash : List Bool → Bool}
    (hCR : Cslib.Crypto.CorrelationRobust hash) {m : ℕ → ℕ}
    (hm : PolynomiallyBounded m) :
    Cslib.Crypto.ComputationallyIndistinguishable
      (cotHashedIdealReceiverView hash m)
      (Cslib.Crypto.Protocols.VOLE.silentROTIdealView m) := by
  rw [funext (cotHashedIdealReceiverView_eq_silentROTOfIdealVOLEView hash m)]
  exact Cslib.Crypto.Protocols.VOLE.silentROT_idealVOLE_sender_indistinguishable hCR hm

end

/-! ### Non-vacuity and boundary witnesses -/

-- Witness `R = BitString 4, k = 2`: hashed correctness and unhashed linear correlation instantiate
-- cleanly.
private example (H : Fin 2 → BitString 4 → Bool) :
    let delta : BitString 4 := fun i => decide (i.val % 2 = 0)
    let zeroPad : Fin 2 → BitString 4 := fun j i => decide (j.val = i.val)
    let choice : Fin 2 → Bool := fun j => decide (j.val = 1)
    let c := cotSample delta zeroPad choice
    (cotHashedReceiver H c 1 =
        if c.choice 1 then (cotHashedSender H c 1).2 else (cotHashedSender H c 1).1) ∧
      c.unchosenPad 0 + c.chosenPad 0 = c.delta :=
  ⟨cotHashToROT_correct H (valid_cotSample _ _ _) 1,
    cotUnhashed_unchosen_add_chosen (valid_cotSample _ _ _) 0⟩

end Cslib.Crypto.Protocols.OT
