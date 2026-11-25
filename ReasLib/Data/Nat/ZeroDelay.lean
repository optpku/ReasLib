module

public import Mathlib.Data.Nat.Basic

/-
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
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
