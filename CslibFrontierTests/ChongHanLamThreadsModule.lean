/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.ChongHanLam.Threads

/-! Clients of the Chong–Han–Lam threads under module encapsulation. -/

set_option linter.privateModule false

open Cslib.Algorithms.ChongHanLam Cslib.Multigraph

-- The schedule evaluates: thread 4 has received two reports after its first phase, and
-- the lists of thread 2 have at most one entry then.
example : reach 4 1 = 2 := by decide

example : cap 2 1 = 1 := by decide

-- A phase of a thread unfolds to one step on the lists before it.
example {V E W : Type*} [LinearOrder W] (ends : E → Sym2 V) (w : E → W) (S : Finset E)
    (bound : ℕ → ℕ) (B : ℕ → Set E) (i : ℕ) :
    lists ends w S bound B i 1 =
      step ends w (initial ends w S (cap i 0)) (between B (reach i 0) (reach i 1))
        (bound (cap i 0)) (cap i 1) := by
  rw [lists_succ, lists_zero]

-- The paper's length test, `c ^ 2`, is an instance of the forest theorem.
example {V E W : Type*} [LinearOrder W] [Finite V] (ends : E → Sym2 V) (w : E → W)
    (S : Finset E) (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) {n : ℕ} (hn : Nat.card V < 2 ^ (n + 1)) :
    upTo (report ends w S (· ^ 2)) n = msf ends w S :=
  upTo_report_eq_msf hw hloop hpar (fun _ => le_rfl) hn
