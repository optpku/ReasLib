/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Nonnegative combinations of positive semidefinite matrices

The cone of real positive semidefinite matrices is closed under two-term
nonnegative linear combinations. `Matrix.PosSemidef.nonneg_smul_add` applies this
closure directly to `a • A + b • B` when both coefficients are nonnegative.
-/

public section

namespace Matrix.PosSemidef

/-- A nonnegative real linear combination of positive semidefinite matrices is positive
semidefinite. -/
theorem nonneg_smul_add {ι : Type*} (A B : Matrix ι ι ℝ)
    (a b : ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • A + b • B).PosSemidef := by
  exact (hA.smul ha).add (hB.smul hb)

end Matrix.PosSemidef
