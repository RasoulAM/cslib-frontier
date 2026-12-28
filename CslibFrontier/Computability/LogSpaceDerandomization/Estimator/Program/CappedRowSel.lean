/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedClose
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRoutes
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedStartFrame

/-!
# The row procedures of the capped descent under one selection

The row procedures of the capped descent with the start test of a root row (`expDescent`) meet
their specifications under any selection `sel` of specifications that `RowSel` names. This file
collects the procedure numbers (`CapRowProcs`) and the contracts and layout facts that the nine
row procedures assume (`CapRowContracts`), and proves the nine specifications from them
(`capRowSel_holdsAt`): the start test inside the frame of its root (`capAdmits_holdsAt`), and the
other eight from the layers of D14. It also gives the specification of the procedure of the inverse
route value inside the frame of a row (`routeBackValueSpec`), which `routeBackBody` meets.

## Main definitions

* `CapRowProcs`: the numbers and budgets of the procedures that the row procedures call.
* `CapRowContracts`: their contracts and the facts of the layout.
* `routeBackValueSpec`: the specification of the inverse route value in a frame.

## Main results

* `capRowSel_holdsAt`: the nine row procedures meet their specifications under `RowSel`.
* `routeBackValue_call`: a call of the inverse route value, from `routeBackBody`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open Turing.CounterProgram.WithCalls.Digits
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression
open NormalizedMoments

variable {P : ℕ} [Fact P.Prime]

/-! ### The inverse route value in a frame -/

section RouteBackValue

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ)
  (M₀ tokens : ℕ) (admits : ℕ → ℕ → Bool) (K s : ℕ) (A : RowArgIdx) (Y : RowCallIdx)

/-- **The specification of the inverse route value** on `[ℓ, code]` in registers that hold the
frame of a row whose values fit (`RouteBackFits`) and have the origin `Org`: the registers stay,
and the value is `routeBackValue` for every row whose frame they hold, within the budget `nb`. -/
def routeBackValueSpec (Org : List ℕ → Prop) (G nb : ℕ) : Spec where
  pre _ g args := ∃ ℓ code r, args = [ℓ, code] ∧ FrameAt A Y r g ∧ Org g ∧ width g ≤ G ∧
    ℓ < 2 ^ s ∧ code < 2 ^ s ∧ RouteBackFits s (r : DescentRow P).budget ℓ code
  post _ g args g' v := g' = g ∧ ∀ r : DescentRow P, FrameAt A Y r g →
    v = routeBackValue read p N ζBits ηBits c margin base low M₀ tokens admits K (Y.curAt g) r
      (args.getD 0 0) (args.getD 1 0)
  need _ _ _ := nb

variable {read p N ζBits ηBits c margin base low M₀ tokens admits K s A Y}

/-- The inverse route value is at most the bound of the ordinals of its group. -/
private theorem routeBackValue_le {x : ℕ} {r : DescentRow P} {ℓ code : ℕ} :
    routeBackValue read p N ζBits ηBits c margin base low M₀ tokens admits K x r ℓ code ≤
      r.cap (r.group ℓ) := by
  unfold routeBackValue
  dsimp only
  split_ifs with h <;> omega

/-- **A call of the inverse route value**: if the procedure `rb` has the body `routeBackBody` and
the specification `routeBackValueSpec` under the selection `sel`, then at registers that hold the
frame of a row whose values fit, it keeps them and answers `routeBackValue`, below `2 ^ s`. -/
theorem routeBackValue_call {Q : WithCalls} {w : List Bool} {W G : ℕ} {sel : ℕ → Spec}
    {Org : List ℕ → Prop} {ol cp kp rv rb mk mr nb : ℕ}
    (hS : sel rb = routeBackValueSpec (P := P) read p N ζBits ηBits c margin base low M₀ tokens
      admits K s A Y Org G nb)
    (hbody : Q.body rb = routeBackBody A.budget ol cp kp rv)
    (hol : PrimComputes Q ol fun M ℓ =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) (groups M - 1 - ℓ))
    (hcp : PrimComputes Q cp fun M ℓ =>
      compatibleCapacity concreteParams.K (groups M) (groups M - 1 - ℓ))
    (hk : KeepCall (P := P) read p N ζBits ηBits c margin Q w W G s (Spec.pick sel) A Y Org kp
      mk)
    (hrv : RouteCall (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits K Q w W G s
      (Spec.pick sel) A Y Org rv mr) (hW : 8 * (2 * s + 1) ≤ W)
    (hn : 8 * (2 * s + 1) + 1 + max mk mr ≤ nb)
    {g₁ : List ℕ} {r : DescentRow P} {ℓ code : ℕ} (hfa : FrameAt A Y r g₁) (hog : Org g₁)
    (hg : width g₁ ≤ G)
    (hℓ : ℓ < 2 ^ s) (hc : code < 2 ^ s) (hfit : RouteBackFits s r.budget ℓ code) :
    (Spec.pick sel).Call Q w W G rb g₁ [ℓ, code] nb fun g' v => g' = g₁ ∧
      v = routeBackValue read p N ζBits ηBits c margin base low M₀ tokens admits K (Y.curAt g₁) r
        ℓ code ∧ v < 2 ^ s := by
  rw [Spec.pick_call, hS]
  refine ⟨fun _ => ?_, ⟨ℓ, code, r, rfl, hfa, hog, hg, hℓ, hc, hfit⟩, le_rfl, fun g' v hp => ?_⟩
  · rw [hbody]
    exact routeBackBody_triple hol hcp hk hrv hW hn hfa hog hg hℓ hc hfit
  · obtain ⟨rfl, hv⟩ := hp
    refine ⟨rfl, hv r hfa, ?_⟩
    rw [hv r hfa]
    exact routeBackValue_le.trans_lt hfit.2.2.1

end RouteBackValue

/-! ### The contracts of the row procedures -/

/-- **The procedures that the row procedures call**: their numbers and budgets. -/
structure CapRowProcs where
  /-- The frame procedure. -/
  fr : ℕ
  /-- The clearing procedure. -/
  cl : ℕ
  /-- The budget of the frame procedure. -/
  m₁ : ℕ
  /-- The budget of the clearing procedure. -/
  m₃ : ℕ
  /-- The child code in a frame. -/
  dc : ℕ
  /-- The pop bounds in a frame. -/
  dp : ℕ
  /-- The route value in a frame. -/
  rv : ℕ
  /-- The inverse route value in a frame. -/
  rb : ℕ
  /-- The budget of the procedures in a frame. -/
  m₂ : ℕ
  /-- The kind procedure of the move of a line. -/
  kdU : ℕ
  /-- The kind procedure of the undone move of a line. -/
  kdB : ℕ
  /-- The move of a line along a lower row. -/
  lu : ℕ
  /-- The move of a line of exact kind. -/
  xu : ℕ
  /-- The move of a line that enters a child row. -/
  eu : ℕ
  /-- The move of a line that enters a copy row. -/
  cu : ℕ
  /-- The undone move of a line along a lower row. -/
  lb : ℕ
  /-- The undone move of a line of exact kind. -/
  xb : ℕ
  /-- The undone move of a line that enters a child row. -/
  eb : ℕ
  /-- The undone move of a line that enters a copy row. -/
  cb : ℕ
  /-- The budget of the kind procedures. -/
  mkd : ℕ
  /-- The budget of the moves and the undone moves. -/
  mmv : ℕ
  /-- The cursor register. -/
  cur : ℕ
  /-- The code of the cursor after the final map. -/
  cc : ℕ
  /-- The code of the cursor before the final map. -/
  uc : ℕ
  /-- The budget of the codes of the cursor. -/
  mc : ℕ
  /-- The frame procedure of the root, for the start test. -/
  rf : ℕ
  /-- The start test procedure in the frame of the root. -/
  st : ℕ

section Contracts

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision : ℕ) (base : Move ℕ)
  (low : RowCallData concreteParams.m → Move ℕ) (M₀ tokens K : ℕ) (root : DescentRow P)
  (Lb : ℕ → Prop) (Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop) (Q : WithCalls) (w : List Bool)
  (W G s : ℕ) (S : Spec) (A : RowArgIdx) (Y : RowCallIdx) (a : PreIdx) (B : ℕ)
  (nRow nRoute : List Record → ℕ → ℕ) (X : CapRowProcs)

local notation "𝒞" => capDescent read p N ζBits ηBits c margin base low M₀ tokens
  (capAdmits read p N ζBits ηBits c margin precision root) K

open Classical in
/-- **The contracts of the row procedures** of the capped descent with the start test of `root`,
with the procedures `X`: the facts of the layout `Rb`, the bounds of the arguments at legal
states, the budgets, the bodies of the nine row procedures, and the contracts of the procedures
they call. -/
structure CapRowContracts : Prop where
  /-- The layout has at least seven frame registers. -/
  hB : 7 ≤ B
  /-- The layout determines the position. -/
  hx : ∀ f g x x', Rb f g x → Rb f g x' → x = x'
  /-- The register width holds six frames of arguments, as the undone move of a line needs. -/
  hW : 6 * (2 * s + 1) ≤ W
  /-- The word size holds the four kinds of moves. -/
  hs : 4 < 2 ^ s
  /-- The node register is not the cursor register. -/
  hnc : a.node ≠ X.cur
  /-- The frame procedure and its clearing procedure. -/
  frame : FrameCall Q w W G s S 𝒞 root Lb Rb a.node B A Y X.fr X.cl X.m₁ X.m₃
  /-- The child code in a frame. -/
  childVal : ∀ (r : DescentRow P) g₁ u v, FrameAt A Y r g₁ → width g₁ ≤ G → u < 2 ^ s →
    v < 2 ^ s → S.Call Q w W G X.dc g₁ [u, v] X.m₂ fun g' z => g' = g₁ ∧
      z = childCodeData p N M₀ (.ofTask r.task) r.budget u v ∧ z < 2 ^ s
  /-- The pop bounds in a frame. -/
  popOkVal : ∀ (r : DescentRow P) g₁ u v, FrameAt A Y r g₁ → width g₁ ≤ G → u < 2 ^ s →
    v < 2 ^ s → S.Call Q w W G X.dp g₁ [u, v] X.m₂ fun g' z => g' = g₁ ∧
      z = (popOkData p N tokens r.budget u v).toNat ∧ z < 2 ^ s
  /-- The route value in a frame. -/
  routeVal : RouteCall (P := P) read p N ζBits ηBits c margin base low M₀ tokens
    (capAdmits read p N ζBits ηBits c margin precision root) K Q w W G s S A Y
    (FrameOrigin Q w W G s S 𝒞 root Lb Rb a.node B A Y X.fr X.cl X.m₁ X.m₃) X.rv X.m₂
  /-- The inverse route value in a frame. -/
  routeBackVal : ∀ (r : DescentRow P) g₁ u v, FrameAt A Y r g₁ →
    FrameOrigin Q w W G s S 𝒞 root Lb Rb a.node B A Y X.fr X.cl X.m₁ X.m₃ g₁ → width g₁ ≤ G →
    u < 2 ^ s → v < 2 ^ s → S.Call Q w W G X.rb g₁ [u, v] X.m₂ fun g' z => g' = g₁ ∧
      z = routeBackValue read p N ζBits ηBits c margin base low M₀ tokens
        (capAdmits read p N ζBits ηBits c margin precision root) K (Y.curAt g₁) r u v ∧ z < 2 ^ s
  /-- The kind of the move of a line. -/
  upKind : KindCall p N M₀ Q w W G S 𝒞 root Lb Rb a.node B (fun k rs ℓ e => k = .chosen rs ℓ e)
    X.kdU X.mkd
  /-- The move of a line along a lower row. -/
  up₁ : UpCall p N M₀ Q w W G s S 𝒞 root Lb Rb a.node B 1 X.lu X.mmv
  /-- The move of a line of exact kind. -/
  up₂ : UpCall p N M₀ Q w W G s S 𝒞 root Lb Rb a.node B 2 X.xu X.mmv
  /-- The move of a line that enters a child row. -/
  up₃ : UpCall p N M₀ Q w W G s S 𝒞 root Lb Rb a.node B 3 X.eu X.mmv
  /-- The move of a line that enters a copy row. -/
  up₄ : UpCall p N M₀ Q w W G s S 𝒞 root Lb Rb a.node B 4 X.cu X.mmv
  /-- The kind of the undone move of a line. -/
  backKind : KindCall p N M₀ Q w W G S 𝒞 root Lb Rb a.node B
    (fun k rs ℓ e => ∃ rc ch d, BackNode k rs rc ch d ∧ ℓ = rc.code ∧ e = rc.term) X.kdB X.mkd
  /-- The undone move of a line along a lower row. -/
  back₁ : BackCall p N M₀ Q w W G S 𝒞 root Lb Rb a.node B 1 X.lb X.mmv
  /-- The undone move of a line of exact kind. -/
  back₂ : BackCall p N M₀ Q w W G S 𝒞 root Lb Rb a.node B 2 X.xb X.mmv
  /-- The undone move of a line that enters a child row. -/
  back₃ : BackCall p N M₀ Q w W G S 𝒞 root Lb Rb a.node B 3 X.eb X.mmv
  /-- The undone move of a line that enters a copy row. -/
  back₄ : BackCall p N M₀ Q w W G S 𝒞 root Lb Rb a.node B 4 X.cb X.mmv
  /-- The code of the cursor after the final map. -/
  close : CloseCall Q w W G s S 𝒞 root Lb Rb a.node B X.cc X.mc
  /-- At a legal arrived or finished node, writing the small cursor after the final map keeps the
  layout at that cursor. -/
  closeCur : ∀ g x k rs r y, EdgeR (Rb (g.getD · 0)) a.node ((𝒞).pk root B) g (x, k) →
    (𝒞).Legal root Lb (x, k) → (k = .arrived rs r ∨ k = .done (r :: rs)) →
    (((𝒞).lineAt root rs r.code r.term).bind fun l => (l.post x).filter l.fits) = some y →
    y < 2 ^ s → Rb (g.getD · 0) (write g X.cur y) y ∧ width (write g X.cur y) ≤ G
  /-- The code of the cursor before the final map. -/
  unclose : UncloseCall Q w W G s S 𝒞 root Lb Rb a.node B X.uc X.mc
  /-- At a legal pop node, writing the small cursor before the final map keeps the layout at that
  cursor. -/
  uncloseCur : ∀ g x rs ℓ n (leaf : Bool) y,
    EdgeR (Rb (g.getD · 0)) a.node ((𝒞).pk root B) g (x, .pop rs ℓ n) →
    (𝒞).Legal root Lb (x, .pop rs ℓ n) → (𝒞).uncloseAt root rs ℓ n leaf x = some y →
    y < 2 ^ s → Rb (g.getD · 0) (write g X.cur y) y ∧ width (write g X.cur y) ≤ G
  /-- The line and term of a legal chosen state are small. -/
  chosenSmall : ∀ x rs ℓ e, (𝒞).Legal root Lb (x, .chosen rs ℓ e) → ℓ < 2 ^ s ∧ e < 2 ^ s
  /-- The line and offset of a legal walk state are small. -/
  walkSmall : ∀ x rs ℓ o, (𝒞).Legal root Lb (x, .walk rs ℓ o) → ℓ < 2 ^ s ∧ o < 2 ^ s
  /-- The arguments of the pop bounds are small. -/
  popOkSmall : ∀ g ℓ m, ((𝒞).popOkSpec root Lb Rb a.node B nRow).pre a.popOk g [ℓ, m] →
    ℓ < 2 ^ s ∧ m < 2 ^ s
  /-- The arguments of the inverse route are small. -/
  routeBackSmall : ∀ g ℓ m,
    ((𝒞).routeBackSpec root Lb Rb a.node B nRoute).pre a.routeBack g [ℓ, m] →
      ℓ < 2 ^ s ∧ m < 2 ^ s
  /-- The arguments of an undone move at a legal state are small. -/
  backSmall : ∀ x k rs rc ch d, (𝒞).Legal root Lb (x, k) → BackNode k rs rc ch d →
    ∀ v ∈ [rc.code, rc.term, rc.token, ch, d], v < 2 ^ s
  /-- The code and term of the closed row at a legal state are small. -/
  closeSmall : ∀ x k rs r, (𝒞).Legal root Lb (x, k) → (k = .arrived rs r ∨ k = .done (r :: rs)) →
    r.code < 2 ^ s ∧ r.term < 2 ^ s
  /-- The line and count of a legal pop state are small. -/
  uncloseSmall : ∀ x rs ℓ n, (𝒞).Legal root Lb (x, .pop rs ℓ n) → ℓ < 2 ^ s ∧ n < 2 ^ s
  /-- The row budget covers a call in a frame. -/
  frameNeed : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + max X.m₁ (max X.m₂ X.m₃) ≤ nRow rs ℓ
  /-- The route budget covers a call in a frame. -/
  routeNeed : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + max X.m₁ (max X.m₂ X.m₃) ≤ nRoute rs ℓ
  /-- The row budget covers the undone move of a line, hence also the move. -/
  backNeed : ∀ rs ℓ, 6 * (2 * s + 1) + 1 + max X.mkd X.mmv ≤ nRow rs ℓ
  /-- The row budget covers the undo of the final map, hence also the final map. -/
  uncloseNeed : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + X.mc ≤ nRow rs ℓ
  /-- The body of the child procedure. -/
  childBody : Q.body a.child = withFrameBody X.fr X.dc X.cl 2 [.reg 0, .reg 1]
  /-- The body of the pop test. -/
  popOkBody : Q.body a.popOk = withFrameBody X.fr X.dp X.cl 2 [.reg 0, .reg 1]
  /-- The body of the route procedure. -/
  routeBody : Q.body a.route = withFrameBody X.fr X.rv X.cl 2 [.reg 0, .reg 1]
  /-- The body of the inverse route procedure. -/
  routeBackBody : Q.body a.routeBack = withFrameBody X.fr X.rb X.cl 2 [.reg 0, .reg 1]
  /-- The body of the move of a line. -/
  upBody : Q.body a.up = kindDispatch 2 X.kdU X.lu X.xu X.eu X.cu [.reg 0, .reg 1]
  /-- The body of the undone move of a line. -/
  backBody : Q.body a.back =
    kindDispatch 5 X.kdB X.lb X.xb X.eb X.cb [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4]
  /-- The body of the final map. -/
  closeBody : Q.body a.close = cursorBody 2 X.cc X.cur [.reg 0, .reg 1]
  /-- The body of the undo of the final map. -/
  uncloseBody : Q.body a.unclose = cursorBody 3 X.uc X.cur [.reg 0, .reg 1, .reg 2]
  /-- The procedures of the frame of the root at the states of the layout. -/
  rootFrame : RootFrameCall Q w W G s S Lb Rb ((frameRegs A Y).zip (frameList root)) X.rf X.cl
    X.m₁ X.m₃
  /-- The start test in the frame of the root. -/
  start : ∀ g x i, Rb (g.getD · 0) g x → Lb x → i < K → width g ≤ G →
    S.Call Q w W G X.st (writes g ((frameRegs A Y).zip (frameList root))) [i] X.m₂ fun g' v =>
      g' = writes g ((frameRegs A Y).zip (frameList root)) ∧
        v = (capAdmits read p N ζBits ηBits c margin precision root x i).toNat ∧ v < 2 ^ s
  /-- The word size holds the number of calls of the root row. -/
  hK : K ≤ 2 ^ s
  /-- The body of the start test. -/
  admitsBody : Q.body a.admits = withFrameBody X.rf X.st X.cl 1 [.reg 0]

end Contracts

/-! ### The nine row procedures -/

variable {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin precision : ℕ} {base : Move ℕ}
  {low : RowCallData concreteParams.m → Move ℕ} {M₀ tokens K : ℕ} {root : DescentRow P}
  {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {Q : WithCalls} {w : List Bool}
  {W G s : ℕ} {S : Spec} {A : RowArgIdx} {Y : RowCallIdx} {a : PreIdx} {B : ℕ}
  {nRow nRoute : List Record → ℕ → ℕ} {X : CapRowProcs}

/-- **The row procedures of the capped descent meet their specifications** under any selection
`sel` that names them (`RowSel`), from their contracts (`CapRowContracts`): the start test inside
the frame of its root by `capAdmits_holdsAt`, and the other eight by the theorems of their layers.
-/
theorem capRowSel_holdsAt {sel : ℕ → Spec}
    (hsel : (capDescent read p N ζBits ηBits c margin base low M₀ tokens
      (capAdmits read p N ζBits ηBits c margin precision root) K).RowSel root Lb Rb B sel a G
        nRow nRoute)
    (h : CapRowContracts read p N ζBits ηBits c margin precision base low M₀ tokens K root Lb Rb
      Q w W G s S A Y a B nRow nRoute X) {q : ℕ}
    (hq : q ∈ [a.admits, a.route, a.child, a.up, a.close, a.back, a.routeBack, a.popOk,
      a.unclose]) (g args : List ℕ) :
    (sel q).HoldsAt Q w W G q g args := by
  have hW := h.hW
  have hs := h.hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hsel.admits]
    exact capAdmits_holdsAt h.rootFrame h.start (fun h₁ h₂ => h.hx _ _ _ _ h₁ h₂) h.hK (by omega)
      (le_trans (by omega) (h.frameNeed [] 0)) h.admitsBody g args
  · rw [hsel.route]
    exact capRoute_holdsAt h.hB h.frame h.routeVal h.walkSmall (by omega) h.routeNeed
      h.routeBody g args
  · rw [hsel.child]
    exact capChild_holdsAt p N M₀ h.hB h.frame h.childVal h.chosenSmall (by omega) h.frameNeed
      h.childBody g args
  · rw [hsel.up]
    exact capUp_holdsAt p N M₀ h.hB h.upKind h.up₁ h.up₂ h.up₃ h.up₄ h.hx h.chosenSmall hs
      (by omega) (fun rs ℓ => le_trans (by omega) (h.backNeed rs ℓ)) h.upBody g args
  · rw [hsel.close]
    exact close_holdsAt h.hB h.close h.hx h.closeCur h.hnc h.closeSmall (by omega)
      (fun rs ℓ => le_trans (by omega) (h.uncloseNeed rs ℓ)) h.closeBody g args
  · rw [hsel.back]
    exact capBack_holdsAt p N M₀ h.hB h.backKind h.back₁ h.back₂ h.back₃ h.back₄ h.hx
      h.backSmall hs (by omega) h.backNeed h.backBody g args
  · rw [hsel.routeBack]
    exact capRouteBack_holdsAt h.hB h.frame h.routeBackVal h.routeBackSmall (by omega)
      h.routeNeed h.routeBackBody g args
  · rw [hsel.popOk]
    exact capPopOk_holdsAt p N M₀ h.hB h.frame h.popOkVal h.popOkSmall (by omega) h.frameNeed
      h.popOkBody g args
  · rw [hsel.unclose]
    exact unclose_holdsAt h.hB h.unclose h.hx h.uncloseCur h.hnc h.uncloseSmall (by omega)
      (by omega) h.uncloseNeed h.uncloseBody g args

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
