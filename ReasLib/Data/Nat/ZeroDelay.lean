/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Zero-filled delays of sequences

`ADMM.UnitCircle.Supply.zeroDelay` shifts a sequence indexed by
natural numbers by a natural lag `j`. For indices below `j` the
shifted sequence is zero, and evaluation at `k + j` recovers the
original value at `k`.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

namespace ADMM.UnitCircle.Supply

/-- Shift a one-sided sequence by a natural lag, padding all earlier indices with zero. -/
def zeroDelay {X : Type*} [Zero X] (x : ℕ → X) (j k : ℕ) : X :=
  if j ≤ k then x (k - j) else 0

/-- Evaluating at the original index plus the lag recovers the original sequence value. -/
@[simp] theorem zeroDelay_add {X : Type*} [Zero X] (x : ℕ → X) (j k : ℕ) :
    zeroDelay x j (k + j) = x k := by simp [zeroDelay]

end ADMM.UnitCircle.Supply
