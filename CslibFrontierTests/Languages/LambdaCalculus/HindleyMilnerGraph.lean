/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Collect
meta import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Collect

/-!
# Shared HM signatures

Check aliasing in a compacted type, fresh relocation between uses, and
small end-to-end calls of the minimum-writing program, including the
source-order transfer from the last successful solve.
-/

-- No public fixtures.
set_option linter.privateModule false
-- These checks execute the table operations and solver.
set_option linter.hashCommand false

namespace CslibFrontierTests.HindleyMilnerGraph

open Cslib.LambdaCalculus.HindleyMilner

-- Only rows 1 and 4 are live. Both children precede the root.
private def padded : Signature :=
  ⟨5, 4, fun i => if i = 4 then some (1, 1) else none⟩

private def identityShape (s : Signature) : Bool :=
  match s.edges s.root with
  | some (i, j) => s.size == 2 && i == j && (s.edges i).isNone
  | none => false

#guard identityShape padded.trim && padded.trim.root.val == 1

-- The first job is an identity. The second applies two fresh copies of its
-- signature. Each copy has one leaf and two edges to it. The two occurrences
-- refer to different roots, and the first job still refers to its own binder.
private def placed : Bool :=
  let rs : List Region := [.abs (.bvar 0), .app (.fvar 0) (.fvar 0)]
  let saved := RoundTable.savedTable 1 (fun _ : Fin 1 => padded)
  let rows := RoundTable.batchRows 1 rs (RoundTable.slotAt saved)
  match rows.toList with
  | [.abs body, .bound param, .arrow a b, .bound x, .arrow c d, .bound y,
      .app fn arg, .bound left, .bound right] =>
    body.val == 1 && param.val == 0 &&
    a == b && b == x && x.val == 3 && c == d && d == y && y.val == 5 &&
    fn.val == 7 && arg.val == 8 && left.val == 2 && right.val == 4 &&
    (List.ofFn (RoundTable.jobRoot 1 rs)).map Fin.val == [0, 12]
  | _ => false

#guard placed
#guard (Batch.annotate Kernel.minCrcw 0 (.var 0)).isNone

-- A scoped type error must return a measured rejection with no labels.
#guard (Batch.annotate Kernel.minCrcw 0 (.lam (.app (.var 0) (.var 0)))).any fun out =>
  match out.inference.result.answer.verdict with
  | .rejected => out.labels.isNone
  | _ => false

private def firstProjection (s : Signature) : Bool :=
  match s.edges s.root with
  | some (x, body) =>
    match s.edges body with
    | some (y, z) => x == z && x != y && (s.edges x).isNone && (s.edges y).isNone
    | none => false
  | none => false

private def arrowAt (labels : Batch.Labels) (parent dom cod : ℕ) : Bool :=
  (labels.read parent).any fun s =>
    (s.edges s.root).any fun (x, y) =>
      some x.val == labels.label dom && some y.val == labels.label cod

-- For λx. let y = λz. x in y the saved y takes x as an extra argument.
-- The lambda in the definition has distinct argument and result types.
-- The occurrence of x and the captured argument share a single vertex.
private def order (labels : Batch.Labels) : Bool :=
  let name := labels.label
  (List.range 8).all (fun i => (labels.read i).isSome) &&
    arrowAt labels 0 1 2 && arrowAt labels 3 6 4 && arrowAt labels 4 5 6 &&
    name 0 != name 3 && name 2 == name 7 && name 5 != name 6 &&
    (name 8).isNone && labels.usage.time == 5 && labels.usage.work == 33

-- The saved signature needs two arrows and two distinct leaves. The first
-- slot is too small. Charge both invocations and the final transfer.
private def doubled : Bool :=
  let term := Expr.lam (.letE (.lam (.var 1)) (.var 0))
  match Batch.annotate Kernel.minCrcw 0 term with
  | none => false
  | some out =>
    let res := out.inference
    match res.result.answer.verdict with
    | .complete s =>
      let views := res.result.views
      res.last == 1 && res.used.time > res.result.answer.usage.time &&
        res.used.work > res.result.answer.usage.work && firstProjection s &&
        (views.scheme 0 1).any (fun g => firstProjection g.graph) &&
        (views.saved 1).isNone && out.labels.any order &&
        out.usage.time == res.used.time + 5 && out.usage.work == res.used.work + 33
    | _ => false

#guard doubled

end CslibFrontierTests.HindleyMilnerGraph
