/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Chain
import Mathlib.Data.List.OfFn

/-!
# FIPS 205 WOTS+ public-key reconstruction

This module implements FIPS 205, Section 5.3, Algorithm 8. It reconstructs the WOTS+ public-key
value associated with a message and signature: the common message/checksum digits select the
start of each remaining hash-chain suffix, the chain end nodes are concatenated in canonical
order, and one `T_len` call (`tL`) compresses them under a `WOTS_PK` address.

Algorithm 8 is called with an address of type `WOTS_HASH`. As for the addressed calls,
`wotsPkFromSig` accepts every `Address`, and setting the address type is the caller's
responsibility. The transition to `WOTS_PK` clears all type-dependent words before restoring only
the key-pair word, exactly as in Algorithm 8.

This module is definitions only: its theorems are the equations that specify its definitions. It
does not implement WOTS+ key generation or signing, and it does not prove that a generated
signature reconstructs its generated public key, which is the first real property of Algorithm 8
and needs Algorithms 6 and 7 (#4987). It establishes no one-time, classical or quantum security
and supplies no hash-call counts or machine, program-size, gate, qubit or query costs.

## Main definitions

* `Cslib.Crypto.SLHDSA.WOTS.Signature`: exactly `len` consecutive `n`-byte blocks.
* `Cslib.Crypto.SLHDSA.WOTS.publicKeyAddress`: the `WOTS_PK` address of Algorithm 8.
* `Cslib.Crypto.SLHDSA.WOTS.chainEndNodes`: the Algorithm 8 chain-end array.
* `Cslib.Crypto.SLHDSA.WOTS.publicKeyInput`: the canonical `len * n` byte compression input.
* `Cslib.Crypto.SLHDSA.WOTS.wotsPkFromSig`: FIPS 205 Algorithm 8.

## References

* [NIST, *Stateless Hash-Based Digital Signature Standard*, Sections 5 and 5.3,
  Algorithms 5 and 8][NISTFIPS205]
-/

public section

namespace Cslib.Crypto.SLHDSA.WOTS

open Cslib.BitString Cslib.Crypto Cslib.Crypto.SLHDSA

/-- A WOTS+ signature is exactly `len` consecutive `n`-byte strings. -/
abbrev Signature (p : SecurityBytes) := Fin (len p) → NBytes p

/-- Algorithm 8 lines 12--14: clear the payload while changing to `WOTS_PK`, then restore the
key-pair word from the WOTS hash address. -/
@[expose] def publicKeyAddress (address : Address) : Address :=
  (address.setTypeAndClear .wotsPK).setKeyPairAddress address.word5

/-- Algorithm 8 sets the address type to `WOTS_PK`. -/
@[simp, scoped grind =] theorem publicKeyAddress_type (address : Address) :
    (publicKeyAddress address).addressType = .wotsPK :=
  rfl

/-- Algorithm 8 preserves the key-pair word from the WOTS hash address. -/
@[simp, scoped grind =] theorem publicKeyAddress_keyPair (address : Address) :
    (publicKeyAddress address).word5 = address.word5 :=
  rfl

/-- Algorithm 8 clears words 6 and 7 in the `WOTS_PK` compression address. -/
@[simp] theorem publicKeyAddress_padding (address : Address) :
    (publicKeyAddress address).word6 = 0 ∧ (publicKeyAddress address).word7 = 0 :=
  ⟨rfl, rfl⟩

/-- Algorithm 8 lines 8--11: finish every chain from the signature-selected node. -/
def chainEndNodes (family : HashFamily) {p : SecurityBytes} (sig : Signature p) (M : Message p)
    (publicSeed : NBytes p) (address : Address) : Fin (len p) → NBytes p := fun i =>
  chain family (sig i) (digits M i).val (w - 1 - (digits M i).val) publicSeed
    (address.setChainAddress ⟨i, i.isLt.trans_le ((len_le_67 p).trans (by decide))⟩) (by
      have hi := (digits M i).isLt
      omega)

/-- Pointwise Algorithm 8 equation: chain end `i` starts at digit `msg[i]` and runs the
`w - 1 - msg[i]` remaining steps under chain address `i`. -/
theorem chainEndNodes_eq_chain (family : HashFamily) {p : SecurityBytes} (sig : Signature p)
    (M : Message p) (publicSeed : NBytes p) (address : Address) (i : Fin (len p)) :
    chainEndNodes family sig M publicSeed address i =
      chain family (sig i) (digits M i).val (w - 1 - (digits M i).val) publicSeed
        (address.setChainAddress ⟨i, i.isLt.trans_le ((len_le_67 p).trans (by decide))⟩) (by
          have hi := (digits M i).isLt
          omega) :=
  (rfl)

/-- The `len` chain ends concatenated as the exact `len * n` byte input to `T_len`. Execution
materializes each chain end once before concatenating its bytes. -/
def publicKeyInput (family : HashFamily) {p : SecurityBytes} (sig : Signature p) (M : Message p)
    (publicSeed : NBytes p) (address : Address) : LBlocksBytes p (len p) :=
  FixedBytes.ofListExact
    (List.ofFn fun i => (chainEndNodes family sig M publicSeed address i).toList).flatten
    (by
      change (List.ofFn fun i =>
        List.ofFn (chainEndNodes family sig M publicSeed address i)).flatten.length =
        len p * p.count
      rw [← ofFn_blocksEquiv_symm, List.length_ofFn])

/-- The materialized compression input agrees identically with `blocksEquiv.symm` applied to the
chain end array. -/
theorem publicKeyInput_eq_blocksEquiv_symm (family : HashFamily) {p : SecurityBytes}
    (sig : Signature p) (M : Message p) (publicSeed : NBytes p) (address : Address) :
    publicKeyInput family sig M publicSeed address =
      blocksEquiv.symm (chainEndNodes family sig M publicSeed address) := by
  apply List.ofFn_injective
  change (publicKeyInput family sig M publicSeed address).toList =
    List.ofFn (blocksEquiv.symm (chainEndNodes family sig M publicSeed address))
  rw [publicKeyInput, FixedBytes.toList_ofListExact, ofFn_blocksEquiv_symm]
  rfl

/-- Canonical block order: byte `j` of compression block `i` is byte `j` of chain end `i`. -/
@[simp, scoped grind =] theorem publicKeyInput_apply (family : HashFamily) {p : SecurityBytes}
    (sig : Signature p) (M : Message p) (publicSeed : NBytes p) (address : Address)
    (i : Fin (len p)) (j : Fin p.count) :
    publicKeyInput family sig M publicSeed address (finProdFinEquiv (i, j)) =
      chainEndNodes family sig M publicSeed address i j := by
  rw [publicKeyInput_eq_blocksEquiv_symm, blocksEquiv_symm_apply, Equiv.symm_apply_apply]

/-- FIPS 205 Algorithm 8 (`wots_pkFromSig`): one `T_len` call over the chain ends, under the
`WOTS_PK` address. -/
def wotsPkFromSig (family : HashFamily) {p : SecurityBytes} (sig : Signature p) (M : Message p)
    (publicSeed : NBytes p) (address : Address) : NBytes p :=
  tL family (len p) publicSeed (publicKeyAddress address)
    (publicKeyInput family sig M publicSeed address)

/-- Algorithm 8 is one `T_len` call over the canonical array of chain ends. -/
theorem wotsPkFromSig_eq (family : HashFamily) {p : SecurityBytes} (sig : Signature p)
    (M : Message p) (publicSeed : NBytes p) (address : Address) :
    wotsPkFromSig family sig M publicSeed address =
      tL family (len p) publicSeed (publicKeyAddress address)
        (publicKeyInput family sig M publicSeed address) :=
  (rfl)

/-- Materialized `Vector` evaluator for one chain end of `chainEndNodes`. -/
@[noinline] def chainEndNodesVec (family : HashFamily) {p : SecurityBytes} (sig : Signature p)
    (M : Message p) (publicSeed : NBytes p) (address : Address) (i : Fin (len p)) :
    Vector Byte p.count :=
  chainVec family (sig i) (digits M i).val (w - 1 - (digits M i).val) publicSeed
    (address.setChainAddress ⟨i, i.isLt.trans_le ((len_le_67 p).trans (by decide))⟩) (by
      have hi := (digits M i).isLt
      omega)

/-- Materialized `Vector`-backed compiler implementation of `chainEndNodes`. -/
@[expose, macro_inline] def chainEndNodesImpl (family : HashFamily) {p : SecurityBytes}
    (sig : Signature p) (M : Message p) (publicSeed : NBytes p) (address : Address)
    (i : Fin (len p)) : NBytes p :=
  have v := chainEndNodesVec family sig M publicSeed address i
  fun j => v[j.val]

/-- Proved compiler replacement of `chainEndNodes` by `chainEndNodesImpl`. -/
@[csimp] theorem chainEndNodes_eq_chainEndNodesImpl : @chainEndNodes = @chainEndNodesImpl := by
  funext family p sig M publicSeed address i
  rw [chainEndNodes_eq_chain, chain_eq_chainImpl]
  rfl

/-- Materialized `Vector` evaluator for `publicKeyInput`, running each WOTS+ chain once. -/
@[noinline] def publicKeyInputVec (family : HashFamily) {p : SecurityBytes} (sig : Signature p)
    (M : Message p) (publicSeed : NBytes p) (address : Address) :
    Vector Byte (len p * p.count) :=
  let chunks : List (List Byte) := List.ofFn fun i : Fin (len p) =>
    (chainEndNodesVec family sig M publicSeed address i).toList
  ⟨chunks.flatten.toArray, by
    have hlen : chunks.flatten.length = len p * p.count := by
      have hfn : chunks = List.ofFn fun i : Fin (len p) =>
          List.ofFn (chainEndNodes family sig M publicSeed address i) := by
        refine List.ofFn_inj.2 (funext fun i => ?_)
        rw [chainEndNodes_eq_chainEndNodesImpl]
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp [chainEndNodesImpl]
      rw [hfn, ← ofFn_blocksEquiv_symm, List.length_ofFn]
    simpa using hlen⟩

/-- Materialized `Vector`-backed compiler implementation of `publicKeyInput`. -/
@[expose, macro_inline] def publicKeyInputImpl (family : HashFamily) {p : SecurityBytes}
    (sig : Signature p) (M : Message p) (publicSeed : NBytes p) (address : Address) :
    LBlocksBytes p (len p) :=
  have v := publicKeyInputVec family sig M publicSeed address
  fun k => v[k.val]

/-- Proved compiler replacement of `publicKeyInput` by `publicKeyInputImpl`. -/
@[csimp] theorem publicKeyInput_eq_publicKeyInputImpl :
    @publicKeyInput = @publicKeyInputImpl := by
  funext family p sig M publicSeed address
  apply List.ofFn_injective
  change (publicKeyInput family sig M publicSeed address).toList =
    List.ofFn (publicKeyInputImpl family sig M publicSeed address)
  rw [publicKeyInput, FixedBytes.toList_ofListExact]
  have hchunks :
      (List.ofFn fun i : Fin (len p) =>
        (chainEndNodes family sig M publicSeed address i).toList) =
      (List.ofFn fun i : Fin (len p) =>
        (chainEndNodesVec family sig M publicSeed address i).toList) := by
    refine List.ofFn_inj.2 (funext fun i => ?_)
    rw [chainEndNodes_eq_chainEndNodesImpl]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp [FixedBytes.toList, chainEndNodesImpl]
  rw [hchunks]
  refine List.ext_getElem (by
    have hsz := (publicKeyInputVec family sig M publicSeed address).size_toArray
    simpa [publicKeyInputVec] using hsz) fun j hj _ => ?_
  simp [publicKeyInputImpl, publicKeyInputVec]

/-- Materialized `Vector` evaluator for `wotsPkFromSig`, running each chain and `T_len` once. -/
@[noinline] def wotsPkFromSigVec (family : HashFamily) {p : SecurityBytes} (sig : Signature p)
    (M : Message p) (publicSeed : NBytes p) (address : Address) : Vector Byte p.count :=
  let inp := publicKeyInputVec family sig M publicSeed address
  tLVec family (len p) publicSeed (publicKeyAddress address) (fun k => inp[k.val])

/-- Materialized `Vector`-backed compiler implementation of `wotsPkFromSig`. -/
@[expose, macro_inline] def wotsPkFromSigImpl (family : HashFamily) {p : SecurityBytes}
    (sig : Signature p) (M : Message p) (publicSeed : NBytes p) (address : Address) : NBytes p :=
  have v := wotsPkFromSigVec family sig M publicSeed address
  fun i => v[i.val]

/-- Proved compiler replacement of `wotsPkFromSig` by `wotsPkFromSigImpl`. -/
@[csimp] theorem wotsPkFromSig_eq_wotsPkFromSigImpl : @wotsPkFromSig = @wotsPkFromSigImpl := by
  funext family p sig M publicSeed address
  rw [wotsPkFromSig_eq, publicKeyInput_eq_publicKeyInputImpl]
  have ht := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun tL_eq_tLImpl family) p)
    (len p)) publicSeed) (publicKeyAddress address))
    (publicKeyInputImpl family sig M publicSeed address)
  simpa only [tLImpl, wotsPkFromSigImpl, wotsPkFromSigVec, publicKeyInputImpl] using ht

end Cslib.Crypto.SLHDSA.WOTS
