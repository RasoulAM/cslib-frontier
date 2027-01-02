/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Languages.Layout.CellExtract
meta import CslibFrontier.Languages.Layout.CellExtract

/-!
# GDSII Hierarchy Flattening Tests

Kernel-checked (`decide +kernel`) specification checks and compiled `#guard` regression tests for
`Cslib.Layout.Gds.flatten`, `Cslib.Layout.Gds.flattenFast`, and `Cslib.Layout.extract`:

1. Exact validation parity on malformed libraries (empty library, missing `top`, repeated
   structure names before and after `top`, repeated name combined with undefined reference
   precedence, self-reference, forward reference, and dangling reference inside unreferenced dead
   structures after `top`).
2. Multi-level hierarchy, dihedral transformations, and diamond DAG shape-ordering parity between
   kernel evaluation of `flatten` and compiled evaluation of `flattenFast`.
3. Runtime scaling and laziness checks: a `2,002`-structure library with `64`-byte shared-prefix
   names and `3` references per dead cell, an unreferenced depth-`50` diamond DAG (`2^50` virtual
   shapes outside `top`), a reachable depth-`8` diamond DAG (`256` shapes via memoized sharing),
   and `Cslib.Layout.extract` with `500` unreferenced library cells.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GdsFlatten

open Cslib.Layout
open Cslib.Layout.Gds

set_option linter.hashCommand false

private def nm (s : String) : List UInt8 := s.toUTF8.toList

private def rect (l : Nat) (x0 y0 x1 y1 : Int) : LayerRect := ⟨l, ⟨x0, y0, x1, y1⟩⟩

/-! ### Malformed-library validation and error-precedence parity -/

private def errEmpty : List Cell := []

private def errDupBeforeRef : List Cell :=
  [⟨nm "A", [], []⟩,
   ⟨nm "A", [], [⟨nm "MISSING", .id⟩]⟩]

private def errForwardRef : List Cell :=
  [⟨nm "TOP", [], [⟨nm "LATER", .id⟩]⟩,
   ⟨nm "LATER", [rect 1 0 0 2 2], []⟩]

private def errSelfRef : List Cell :=
  [⟨nm "SELF", [rect 1 0 0 2 2], [⟨nm "SELF", .id⟩]⟩]

private def errDeadBadRefAfterTop : List Cell :=
  [⟨nm "TOP", [rect 1 0 0 4 4], []⟩,
   ⟨nm "DEAD", [], [⟨nm "GHOST", .id⟩]⟩]

private def errDeadDupAfterTop : List Cell :=
  [⟨nm "A", [rect 1 0 0 2 2], []⟩,
   ⟨nm "TOP", [rect 1 0 0 4 4], []⟩,
   ⟨nm "A", [], []⟩]

private def errMsg : Except String (List LayerRect) → Option String
  | .error msg => some msg
  | .ok _ => none

/-- Kernel evaluation of `flatten` enforces exact error messages and error precedence, including on
dead structures appearing after `top`. -/
example :
    errMsg (flatten errEmpty (nm "TOP")) = some "no structure with the top name" ∧
    errMsg (flatten [⟨nm "A", [], []⟩] (nm "TOP")) = some "no structure with the top name" ∧
    errMsg (flatten errDupBeforeRef (nm "A")) = some "repeated structure name" ∧
    errMsg (flatten errForwardRef (nm "TOP")) =
      some "a reference to a structure not defined before it" ∧
    errMsg (flatten errSelfRef (nm "SELF")) =
      some "a reference to a structure not defined before it" ∧
    errMsg (flatten errDeadBadRefAfterTop (nm "TOP")) =
      some "a reference to a structure not defined before it" ∧
    errMsg (flatten errDeadDupAfterTop (nm "TOP")) = some "repeated structure name" := by
  decide +kernel

#guard (flattenFast errEmpty (nm "TOP") == .error "no structure with the top name")
#guard (flattenFast [⟨nm "A", [], []⟩] (nm "TOP") == .error "no structure with the top name")
#guard (flattenFast errDupBeforeRef (nm "A") == .error "repeated structure name")
#guard (flattenFast errForwardRef (nm "TOP") ==
  .error "a reference to a structure not defined before it")
#guard (flattenFast errSelfRef (nm "SELF") ==
  .error "a reference to a structure not defined before it")
#guard (flattenFast errDeadBadRefAfterTop (nm "TOP") ==
  .error "a reference to a structure not defined before it")
#guard (flattenFast errDeadDupAfterTop (nm "TOP") == .error "repeated structure name")

/-! ### Multi-level diamond DAG and dihedral transformation ordering -/

private def diamondLib : List Cell :=
  [⟨nm "LEAF", [rect 1 0 0 2 1, rect 2 0 1 2 2], []⟩,
   ⟨nm "DEAD_EARLY", [rect 9 0 0 99 99], [⟨nm "LEAF", .id⟩]⟩,
   ⟨nm "MID", [rect 3 0 0 1 1],
      [⟨nm "LEAF", ⟨false, 1, (10, 0)⟩⟩, ⟨nm "LEAF", ⟨true, 0, (20, 0)⟩⟩]⟩,
   ⟨nm "TOP", [rect 4 0 0 5 5],
      [⟨nm "MID", ⟨false, 0, (100, 0)⟩⟩, ⟨nm "LEAF", ⟨false, 2, (0, 50)⟩⟩]⟩,
   ⟨nm "DEAD_LATE", [rect 9 1 1 88 88], [⟨nm "MID", .id⟩, ⟨nm "DEAD_EARLY", .id⟩]⟩]

private def diamondExpected : List LayerRect :=
  [rect 4 0 0 5 5,
   rect 3 100 0 101 1,
   rect 1 109 0 110 2,
   rect 2 108 0 109 2,
   rect 1 120 (-1) 122 0,
   rect 2 120 (-2) 122 (-1),
   rect 1 (-2) 49 0 50,
   rect 2 (-2) 48 0 49]

/-- Kernel evaluation of `flatten` on `diamondLib` matches `diamondExpected`, ignoring dead cells
before and after `TOP` while preserving exact left-to-right pre-order shape ordering. -/
example : (flatten diamondLib (nm "TOP")).toOption = some diamondExpected := by
  decide +kernel

/-- Pointwise kernel instantiation of `flatten_eq_flattenFast` on `diamondLib`. -/
example : flatten diamondLib (nm "TOP") = flattenFast diamondLib (nm "TOP") :=
  congrFun (congrFun flatten_eq_flattenFast diamondLib) (nm "TOP")

#guard (flattenFast diamondLib (nm "TOP") == .ok diamondExpected)
#guard (flatten diamondLib (nm "TOP") == .ok diamondExpected)

/-! ### Runtime scaling, laziness, and memoization regressions -/

private def mkDeadChainLib (numDead : Nat) : List Cell × List UInt8 :=
  let pfx := String.ofList (List.replicate 64 'X')
  let baseName := nm (pfx ++ "_0")
  let c0 : Cell := ⟨baseName, [], []⟩
  let ref0 : Ref := ⟨baseName, .id⟩
  let dead := (List.range numDead).map fun k =>
    (⟨nm (pfx ++ s!"_{k + 1}"), [], [ref0, ref0, ref0]⟩ : Cell)
  let topName := nm "TOP"
  let topCell : Cell := ⟨topName, [rect 1 0 0 10 10], []⟩
  (c0 :: dead ++ [topCell], topName)

-- 2,002 cells with 64-byte shared-prefix names and 6,000 dead SREFs.
#guard
  let (cells, top) := mkDeadChainLib 2000
  (flatten cells top == .ok [rect 1 0 0 10 10])

-- Unreferenced depth-50 diamond DAG (`2^50` virtual shapes in dead structures) + 1-shape `TOP`.
private def mkDeadExpDiamondLib (depth : Nat) : List Cell × List UInt8 :=
  let d0 : Cell := ⟨nm "D_0", [rect 7 0 0 1 1], []⟩
  let levels := (List.range depth).map fun k =>
    let prev := nm s!"D_{k}"
    (⟨nm s!"D_{k + 1}", [], [⟨prev, .id⟩, ⟨prev, ⟨false, 0, (1, 0)⟩⟩]⟩ : Cell)
  let topName := nm "TOP"
  (d0 :: levels ++ [⟨topName, [rect 1 2 3 4 5], []⟩], topName)

#guard
  let (cells, top) := mkDeadExpDiamondLib 50
  (flatten cells top == .ok [rect 1 2 3 4 5])

-- Reachable depth-8 binary shift DAG (`2^8 = 256` shapes computed via memoized DAG sharing).
private def mkReachableDiamondLib (depth : Nat) : List Cell × List UInt8 :=
  let a0 : Cell := ⟨nm "A_0", [rect 1 0 0 1 1], []⟩
  let levels := (List.range depth).map fun k =>
    let prev := nm s!"A_{k}"
    let step : Int := (2 ^ k : Nat)
    (⟨nm s!"A_{k + 1}", [],
      [⟨prev, .id⟩, ⟨prev, ⟨false, 0, (step, 0)⟩⟩]⟩ : Cell)
  (a0 :: levels, nm s!"A_{depth}")

#guard
  let (cells, top) := mkReachableDiamondLib 8
  let expected := (List.range 256).map fun i => rect 1 (i : Int) 0 ((i : Int) + 1) 1
  (flatten cells top == .ok expected)

-- Downstream `CellExtract.extract` with 500 unreferenced structures in the library.
#guard
  let join := fun a b : Nat => a == b
  let invName := nm "INV"
  let invLib : List LibCell :=
    [⟨invName, [[rect 1 0 0 2 2]], .passive⟩]
  let (deadCells, _) := mkDeadChainLib 500
  let cells := (deadCells.filter fun c => c.name != nm "TOP") ++
    [⟨invName, [], []⟩,
     ⟨nm "TOP", [rect 1 0 0 2 2], [⟨invName, .id⟩]⟩]
  let cert : Extraction :=
    { labels := [(rect 1 0 0 2 2, 0)]
      pinNets := [[0]]
      inputs := [0]
      order := [] }
  (extract join invLib cells (nm "TOP") [[rect 1 0 0 2 2]] cert == .ok ⟨1, [], []⟩)

/-! ### Record alignment, ASCII names, `TEXT` validation, via contact, and extraction boundary -/

private def mkTestStream (libnm strnm : List UInt8) (body : List Record := []) : List Record :=
  [⟨0, 2, [2, 0x58]⟩, ⟨1, 2, List.replicate 24 0⟩, ⟨2, 6, libnm⟩, ⟨3, 5, List.replicate 16 0⟩,
    ⟨5, 2, List.replicate 24 0⟩, ⟨6, 6, strnm⟩] ++ body ++ [⟨7, 0, []⟩, ⟨4, 0, []⟩]

private def joinMetalVia (a b : Nat) : Bool :=
  let m1 := layerKey 1 0
  let v := layerKey 2 0
  let m2 := layerKey 3 0
  a == b || (a == v && (b == m1 || b == m2)) || (b == v && (a == m1 || a == m2))

/-- Kernel regression for Calma GDSII 6.0 even-length record framing and canonical ASCII names. -/
example :
    read [0, 5, 0x06, 0x06, 0x41] = none ∧
    read (encode (mkTestStream [0x4C] [0x43])) = none ∧
    (decode (mkTestStream [0x4C, 0] [0x41, 0x42])).toOption.isSome = true ∧
    (decode (mkTestStream [0x4C, 0] [0x41, 0])).toOption.isSome = true ∧
    (decode (mkTestStream [0x4C, 0] [0x41])).toOption = none ∧
    (decode (mkTestStream [0x4C, 0] [])).toOption = none ∧
    (decode (mkTestStream [0x4C, 0] [0, 0])).toOption = none ∧
    (decode (mkTestStream [0x4C, 0] [0x41, 0, 0, 0])).toOption = none ∧
    (decode (mkTestStream [0x4C, 0] [0x41, 0, 0x42, 0])).toOption = none ∧
    (decode (mkTestStream [0x4C, 0, 0, 0] [0x41, 0])).toOption = none := by
  decide +kernel

/-- Kernel regression for full `TEXT` element field validation. -/
example :
    let textEl (fields : List Record) : List Record :=
      mkTestStream [0x4C, 0] [0x41, 0] ([⟨0x0C, 0, []⟩] ++ fields ++ [⟨0x11, 0, []⟩])
    let lay : Record := ⟨0x0D, 2, [0, 1]⟩
    let tt : Record := ⟨0x16, 2, [0, 0]⟩
    let pt : Record := ⟨0x10, 3, encodeInt32s [1, 1]⟩
    let str : Record := ⟨0x19, 6, [0x61, 0]⟩
    let strans : Record := ⟨0x1A, 1, [0x80, 0]⟩
    let mag1 : Record := ⟨0x1B, 5, [0x41, 0x10, 0, 0, 0, 0, 0, 0]⟩
    let ang90 : Record := ⟨0x1C, 5, [0x42, 0x5A, 0, 0, 0, 0, 0, 0]⟩
    (decode (textEl [lay, tt, ⟨0x17, 1, [0, 0]⟩, ⟨0x21, 2, [0, 0]⟩, strans, mag1, ang90, pt,
      str])).toOption.isSome = true ∧
    (decode (textEl [⟨0x0D, 2, [0xFF, 0xFF]⟩, tt, pt, str])).toOption = none ∧
    (decode (textEl [lay, ⟨0x16, 2, [0xFF, 0xFF]⟩, pt, str])).toOption = none ∧
    (decode (textEl [lay, tt, ⟨0x21, 2, encodeInt16 (-99)⟩, pt, str])).toOption = none ∧
    (decode (textEl [lay, tt, ⟨0x1A, 1, [0xFF, 0xFF]⟩, pt, str])).toOption = none ∧
    (decode (textEl [lay, tt, strans, ⟨0x1B, 5, List.replicate 8 0⟩, pt, str])).toOption = none ∧
    (decode (textEl [lay, tt, strans, ⟨0x1C, 5, [0x42, 0x2D, 0, 0, 0, 0, 0, 0]⟩, pt,
      str])).toOption = none := by
  decide +kernel

/-- Kernel regression for cross-layer via overlap, subcell-via connectivity, and input ports. -/
example :
    let w1 := rect (layerKey 1 0) 0 0 10 2
    let w2 := rect (layerKey 3 0) 8 0 10 10
    let vOk := rect (layerKey 2 0) 8 0 10 2
    let vEdge := rect (layerKey 2 0) 10 0 12 2
    let w2Edge := rect (layerKey 3 0) 12 0 14 2
    let viaCell : Cell := ⟨nm "V", [vOk], []⟩
    let topVia : Cell := ⟨nm "T", [w1, w2], [⟨nm "V", .id⟩]⟩
    let certVia : Extraction := ⟨[(w1, 0), (w2, 0), (vOk, 0)], [[]], [0], []⟩
    let topEdge : Cell := ⟨nm "T", [w1, vEdge, w2Edge], []⟩
    let certEdge : Extraction := ⟨[(w1, 0), (vEdge, 0), (w2Edge, 0)], [], [0], []⟩
    (extract joinMetalVia [] [viaCell, topVia] (nm "T") [[rect (layerKey 1 0) 0 0 2 2]]
        certVia).toOption = some ⟨1, [], []⟩ ∧
      (extract joinMetalVia [] [viaCell, topVia] (nm "T") [[rect (layerKey 1 0) 0 0 2 2]]
        { certVia with inputs := [0, 999] }).toOption = none ∧
      (extract joinMetalVia [] [topEdge] (nm "T") [[rect (layerKey 1 0) 0 0 2 2]]
        certEdge).toOption = none := by
  decide +kernel

#guard
  let w1 := rect (layerKey 1 0) 0 0 10 2
  let w2 := rect (layerKey 3 0) 8 0 10 10
  let vOk := rect (layerKey 2 0) 8 0 10 2
  let viaCell : Cell := ⟨nm "V", [vOk], []⟩
  let topVia : Cell := ⟨nm "T", [w1, w2], [⟨nm "V", .id⟩]⟩
  let certVia : Extraction := ⟨[(w1, 0), (w2, 0), (vOk, 0)], [[]], [0], []⟩
  (extract joinMetalVia [] [viaCell, topVia] (nm "T") [[rect (layerKey 1 0) 0 0 2 2]] certVia ==
    .ok ⟨1, [], []⟩) &&
  !(extract joinMetalVia [] [viaCell, topVia] (nm "T") [[rect (layerKey 1 0) 0 0 2 2]]
    { certVia with inputs := [0, 999] }).isOk

end CslibFrontierTests.GdsFlatten
