/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle Sector-Tweakable Stream Encryption: Definitions

This module defines a domain-separated, salted random-oracle sector-tweakable stream encryption
scheme on `L`-block sectors `Sector L m := Fin L -> BitString m`. Given a public uniform salt
`a : Salt`, secret uniform key `k : K`, and adversary-chosen distinct sector tweak `tw : Tweak`,
encryption XORs each block coordinatewise with the domain-separated mask `H (a, k, tw, i)`:

`encrypt H a k tw ms i := ms i + H (a, k, tw, i)`.

Because each sector uses a distinct tweak `tw` enforced by `used : Finset Tweak` (duplicate tweaks
are rejected with `none` without querying the oracle), there is no nonce-collision term in the
resulting `IND$-CPA` and left-vs-right `IND-CPA` bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSectorEnc.Sector`, `Cslib.Crypto.AIROM.SaltedSectorEnc.Domain`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.StateReply`, `Cslib.Crypto.AIROM.SaltedSectorEnc.Online`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.Adversary`, `Cslib.Crypto.AIROM.SaltedSectorEnc.LROnline`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.LRAdversary`: sector, domain, and adversary types.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.encrypt`, `Cslib.Crypto.AIROM.SaltedSectorEnc.decrypt`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.querySectorM`: pure encryption/decryption and `L`-query mask
  evaluation.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.sectorRealLoop`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.sectorRandLoop`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.sectorRealExp`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.sectorRandExp`: oracle-parameterized sector loops and
  experiments reused by both uncurried and curried `BF-ROM` proofs.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.realLoop`, `Cslib.Crypto.AIROM.SaltedSectorEnc.randLoop`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.realExp`, `Cslib.Crypto.AIROM.SaltedSectorEnc.randExp`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.lrExp`, `Cslib.Crypto.AIROM.SaltedSectorEnc.realGame`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.randGame`, `Cslib.Crypto.AIROM.SaltedSectorEnc.lrGame`:
  adaptive distinct-tweak `q`-sector `IND$-CPA` and left-vs-right `IND-CPA` experiments and games.

## Main results

* `Cslib.Crypto.AIROM.SaltedSectorEnc.decrypt_encrypt`: exact sector decryption correctness.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_querySectorM`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.run_querySectorM`: query bound and semantics of
  `querySectorM`.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_realExp`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_randExp`,
  `Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_lrExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedSectorEnc

open Cslib.ProbOracleComp
open scoped Probability

/-! ### Types and Pure Scheme -/

/-- An `L`-block sector of `m`-bit strings. -/
public abbrev Sector (L m : ℕ) : Type := Fin L → BitString m

/-- Domain of the salted sector-tweakable random oracle `H (a, k, tw, i)`. -/
public abbrev Domain (Salt K Tweak : Type) (L : ℕ) : Type :=
  Salt × K × Tweak × Fin L

/-- Adversary input: public salt paired with optional saved state and previous oracle reply
(`none` indicates a rejected duplicate tweak). -/
public abbrev StateReply (Salt State : Type) (L m : ℕ) : Type :=
  Salt × Option (State × Option (Sector L m))

/-- Online adversary callback for adaptive `IND$-CPA` sector encryption queries. -/
public abbrev Online (Salt K Tweak State : Type) (L m : ℕ) : Type :=
  StateReply Salt State L m →
    ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
      ((Tweak × Sector L m × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `IND$-CPA` sector encryption. -/
public abbrev Adversary (Salt K Tweak State : Type) (L m S : ℕ) : Type :=
  AIROMAdversary (Domain Salt K Tweak L) (BitString m) S
    (StateReply Salt State L m) ((Tweak × Sector L m × State) ⊕ Bool)

/-- Online adversary callback for adaptive left-vs-right `IND-CPA` sector encryption queries. -/
public abbrev LROnline (Salt K Tweak State : Type) (L m : ℕ) : Type :=
  StateReply Salt State L m →
    ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
      ((Tweak × (Sector L m × Sector L m) × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive left-vs-right `IND-CPA` sector encryption. -/
public abbrev LRAdversary (Salt K Tweak State : Type) (L m S : ℕ) : Type :=
  AIROMAdversary (Domain Salt K Tweak L) (BitString m) S
    (StateReply Salt State L m) ((Tweak × (Sector L m × Sector L m) × State) ⊕ Bool)

/-- Encrypt an `L`-block sector `ms` under salt `a`, key `k`, and tweak `tw`. -/
@[expose] public def encrypt {Salt K Tweak : Type} {L m : ℕ}
    (H : Domain Salt K Tweak L → BitString m)
    (a : Salt) (k : K) (tw : Tweak) (ms : Sector L m) : Sector L m :=
  fun i => ms i + H (a, k, tw, i)

/-- Decrypt an `L`-block ciphertext sector `cs` under salt `a`, key `k`, and tweak `tw`. -/
@[expose] public def decrypt {Salt K Tweak : Type} {L m : ℕ}
    (H : Domain Salt K Tweak L → BitString m)
    (a : Salt) (k : K) (tw : Tweak) (cs : Sector L m) : Sector L m :=
  fun i => cs i + H (a, k, tw, i)

/-- Exact decryption correctness for every salt, key, tweak, sector, and block count `L`. -/
@[simp] public theorem decrypt_encrypt {Salt K Tweak : Type} {L m : ℕ}
    (H : Domain Salt K Tweak L → BitString m)
    (a : Salt) (k : K) (tw : Tweak) (ms : Sector L m) :
    decrypt H a k tw (encrypt H a k tw ms) = ms :=
  funext fun i => BitString.add_cancel_right (ms i) (H (a, k, tw, i))

/-! ### Oracle Evaluation of a Sector Mask -/

private noncomputable def querySectorAux {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    (l : ℕ) → l ≤ L →
      ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
        (Fin l → BitString m)
  | 0, _ => pure Fin.elim0
  | l' + 1, hl => do
    let pref ← querySectorAux a k tw l' (Nat.le_of_succ_le hl)
    let blk ← ProbOracleComp.query (a, k, tw, ⟨l', hl⟩)
    pure (Fin.snoc pref blk)

private theorem isQueryBounded_querySectorAux {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    ∀ (l : ℕ) (hl : l ≤ L), (querySectorAux (m := m) a k tw l hl).IsQueryBounded l
  | 0, _ => .pure _ 0
  | l' + 1, hl => by
    unfold querySectorAux
    refine ((isQueryBounded_querySectorAux a k tw l' (Nat.le_of_succ_le hl)).bind
      (m := 1) fun _ => (IsQueryBounded.query (a, k, tw, ⟨l', hl⟩)).bind fun _ =>
        .pure _ 0).mono le_rfl

private theorem run_querySectorAux {Salt K Tweak : Type} {L m : ℕ}
    (H : Domain Salt K Tweak L → BitString m) (a : Salt) (k : K) (tw : Tweak) :
    ∀ (l : ℕ) (hl : l ≤ L),
      (querySectorAux (m := m) a k tw l hl).run (fun x => pure (H x)) =
        pure (fun i : Fin l => H (a, k, tw, ⟨i.val, lt_of_lt_of_le i.isLt hl⟩))
  | 0, _ => by
    unfold querySectorAux
    rw [run_pure]
    congr 1
    funext i
    exact Fin.elim0 i
  | l' + 1, hl => by
    unfold querySectorAux
    rw [run_bind, run_querySectorAux H a k tw l' (Nat.le_of_succ_le hl), pure_bind,
      run_bind, run_query, pure_bind, run_pure]
    congr 1
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Fin.val_last]
    · intro j
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]

/-- Oracle computation querying the full `L`-block mask `fun i => H (a, k, tw, i)`. -/
public noncomputable def querySectorM {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) (Sector L m) :=
  querySectorAux a k tw L le_rfl

/-- `querySectorM` makes at most `L` random-oracle queries. -/
public theorem isQueryBounded_querySectorM {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    (querySectorM (L := L) (m := m) a k tw).IsQueryBounded L :=
  isQueryBounded_querySectorAux a k tw L le_rfl

/-- Running `querySectorM` against `H` returns `fun i => H (a, k, tw, i)`. -/
@[simp] public theorem run_querySectorM {Salt K Tweak : Type} {L m : ℕ}
    (H : Domain Salt K Tweak L → BitString m) (a : Salt) (k : K) (tw : Tweak) :
    (querySectorM (L := L) (m := m) a k tw).run (fun x => pure (H x)) =
      pure (fun i : Fin L => H (a, k, tw, i)) :=
  run_querySectorAux H a k tw L le_rfl

/-! ### Parameterized Sector Loops and Experiments -/

section Parameterized

variable {Salt K Tweak X R Req State : Type} {L m : ℕ} [DecidableEq Tweak]

/-- Adaptive `r`-query real sector-encryption loop parameterized by the oracle slice `(X, R)`
and mask-evaluation routine `queryMask`. -/
@[expose] public noncomputable def sectorRealLoop
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (sel : Req → Sector L m) (a : Salt) (k : K)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (Sector L m)) →
      ProbOracleComp (fun _ : Salt × K × X => R) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (tw, req, st') =>
      if tw ∈ used then
        sectorRealLoop queryMask sel a k B r' used (some (st', none))
      else do
        let pad ← queryMask a k tw
        sectorRealLoop queryMask sel a k B r' (insert tw used)
          (some (st', some (fun i => sel req i + pad i)))

/-- Adaptive `r`-query ideal uniform-sector loop parameterized by the oracle slice `(X, R)`. -/
@[expose] public noncomputable def sectorRandLoop (a : Salt)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (Sector L m)) →
      ProbOracleComp (fun _ : Salt × K × X => R) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (tw, _, st') =>
      if tw ∈ used then
        sectorRandLoop a B r' used (some (st', none))
      else do
        let cs ← ProbOracleComp.sample ($ᵗ Sector L m)
        sectorRandLoop a B r' (insert tw used) (some (st', some cs))

/-- Query bound for `sectorRealLoop` given a per-sector mask query bound `qMask`. -/
public theorem isQueryBounded_sectorRealLoop {T qMask : ℕ}
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (hqm : ∀ a k tw, (queryMask a k tw).IsQueryBounded qMask)
    (sel : Req → Sector L m) (a : Salt) (k : K)
    {B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      (sectorRealLoop queryMask sel a k B r used st).IsQueryBounded ((r + 1) * T + r * qMask)
  | 0, _, st => by
    unfold sectorRealLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, used, st => by
    unfold sectorRealLoop
    have hsum : T + (qMask + ((r' + 1) * T + r' * qMask)) =
        (r' + 2) * T + (r' + 1) * qMask := by ring
    refine ((hB (a, st)).bind (m := qMask + ((r' + 1) * T + r' * qMask)) fun resp => ?_).mono
      hsum.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact (isQueryBounded_sectorRealLoop queryMask hqm sel a k hB r' used _).mono
          (Nat.le_add_left _ qMask)
      · simp only [hmem, ↓reduceIte]
        exact (hqm a k tw).bind fun _ =>
          isQueryBounded_sectorRealLoop queryMask hqm sel a k hB r' (insert tw used) _

/-- Query bound for `sectorRandLoop`. -/
public theorem isQueryBounded_sectorRandLoop {T : ℕ} (a : Salt)
    {B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      (sectorRandLoop a B r used st).IsQueryBounded ((r + 1) * T)
  | 0, _, st => by
    unfold sectorRandLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, used, st => by
    unfold sectorRandLoop
    have hsum : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono hsum.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨tw, _, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact isQueryBounded_sectorRandLoop a hB r' used _
      · simp only [hmem, ↓reduceIte]
        refine ((IsQueryBounded.sample ($ᵗ Sector L m)).bind (m := (r' + 1) * T) fun _ =>
          isQueryBounded_sectorRandLoop a hB r' (insert tw used) _).mono (le_of_eq (zero_add _))

/-- Parameterized real sector-encryption experiment sampling uniform salt and key. -/
@[expose] public noncomputable def sectorRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (sel : Req → Sector L m) (q : ℕ)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  sectorRealLoop queryMask sel a k B q ∅ none

/-- Parameterized ideal random-sector experiment sampling uniform salt. -/
@[expose] public noncomputable def sectorRandExp
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  sectorRandLoop a B q ∅ none

/-- Query bound for `sectorRealExp` given a per-sector mask query bound `qMask`. -/
public theorem isQueryBounded_sectorRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {q T qMask : ℕ}
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (hqm : ∀ a k tw, (queryMask a k tw).IsQueryBounded qMask)
    (sel : Req → Sector L m)
    {B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (sectorRealExp queryMask sel q B).IsQueryBounded ((q + 1) * T + q * qMask) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    ((IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_sectorRealLoop queryMask hqm sel a k hB q ∅ none).mono
      (le_of_eq (zero_add _))).mono (le_of_eq (zero_add _))

/-- Query bound for `sectorRandExp`. -/
public theorem isQueryBounded_sectorRandExp
    [Fintype Salt] [Nonempty Salt] {q T : ℕ}
    {B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (sectorRandExp q B).IsQueryBounded ((q + 1) * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_sectorRandLoop a hB q ∅ none).mono (le_of_eq (zero_add _))

end Parameterized

/-! ### Adaptive Distinct-Tweak Experiments and `AI-ROM` Games -/

section Experiments

variable {Salt K Tweak Req State : Type} {L m : ℕ} [DecidableEq Tweak]

/-- Adaptive `r`-query real sector-encryption loop enforcing distinct tweaks via `used`. -/
public noncomputable abbrev realLoop (sel : Req → Sector L m) (a : Salt) (k : K)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :=
  sectorRealLoop querySectorM sel a k B

/-- Adaptive `r`-query ideal uniform-sector loop matching `realLoop`'s duplicate-tweak policy. -/
public noncomputable abbrev randLoop (a : Salt)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :=
  sectorRandLoop a B

variable [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]

/-- Multi-query real `IND$-CPA` experiment for salted RO sector-tweakable stream encryption. -/
@[expose] public noncomputable def realExp (q : ℕ)
    (B : Online Salt K Tweak State L m) :
    ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) Bool :=
  sectorRealExp querySectorM id q B

omit [Fintype K] [Nonempty K] in
/-- Multi-query ideal random-sector `IND$-CPA` experiment for salted RO sector encryption. -/
@[expose] public noncomputable def randExp (q : ℕ)
    (B : Online Salt K Tweak State L m) :
    ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) Bool :=
  sectorRandExp q B

/-- Multi-query left-vs-right `IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def lrExp (q : ℕ) (side : Bool)
    (B : LROnline Salt K Tweak State L m) :
    ProbOracleComp (fun _ : Domain Salt K Tweak L => BitString m) Bool :=
  sectorRealExp querySectorM (fun p => if side then p.2 else p.1) q B

/-- `realExp q` lifts a per-round `T`-query adversary to `(q + 1) * T + q * L` queries. -/
public theorem isQueryBounded_realExp {q T : ℕ}
    {B : Online Salt K Tweak State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (realExp q B).IsQueryBounded ((q + 1) * T + q * L) :=
  isQueryBounded_sectorRealExp querySectorM isQueryBounded_querySectorM id hB

omit [Fintype K] [Nonempty K] in
/-- `randExp q` lifts a per-round `T`-query adversary to `(q + 1) * T` queries. -/
public theorem isQueryBounded_randExp {q T : ℕ}
    {B : Online Salt K Tweak State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (randExp q B).IsQueryBounded ((q + 1) * T) :=
  isQueryBounded_sectorRandExp hB

/-- `lrExp q side` lifts a per-round `T`-query adversary to `(q + 1) * T + q * L` queries. -/
public theorem isQueryBounded_lrExp {q T : ℕ} (side : Bool)
    {B : LROnline Salt K Tweak State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (lrExp q side B).IsQueryBounded ((q + 1) * T + q * L) :=
  isQueryBounded_sectorRealExp (q := q) querySectorM isQueryBounded_querySectorM
    (fun p : Sector L m × Sector L m => if side then p.2 else p.1) hB

section Games

variable [DecidableEq Salt] [DecidableEq K] [Fintype Tweak]

/-- The `AI-ROM` real `IND$-CPA` game for salted RO sector-tweakable stream encryption. -/
@[expose] public noncomputable def realGame {S : ℕ} (q : ℕ)
    (A : Adversary Salt K Tweak State L m S) : Game :=
  airomGame (realExp q) A

omit [Nonempty K] in
/-- The `AI-ROM` ideal `IND$-CPA` game for salted RO sector-tweakable stream encryption. -/
@[expose] public noncomputable def randGame {S : ℕ} (q : ℕ)
    (A : Adversary Salt K Tweak State L m S) : Game :=
  airomGame (randExp q) A

/-- The `AI-ROM` left-vs-right `IND-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def lrGame {S : ℕ} (q : ℕ) (side : Bool)
    (A : LRAdversary Salt K Tweak State L m S) : Game :=
  airomGame (lrExp q side) A

end Games

end Experiments

end Cslib.Crypto.AIROM.SaltedSectorEnc
