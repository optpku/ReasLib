/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The precision-form Gauss–Markov operator

For a design matrix `K` and noise covariance `C_N`, this module defines
the data-to-parameter matrix `(Kᵀ C_N⁻¹ K)⁻¹ Kᵀ C_N⁻¹`. The defining
identity holds for all matrices of the given sizes because the matrix
inverse is total and takes singular matrices to zero.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped Matrix

namespace LinearGaussian

universe u v

section

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- The precision-form Gauss–Markov operator matrix `(Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹`
for a real design matrix `K` and noise covariance matrix `C_N`. Each inverse is the total
matrix inverse, which is zero on singular matrices. -/
@[expose] def gaussMarkovOperator (K : Matrix m n ℝ) (C_N : Matrix m m ℝ) : Matrix n m ℝ :=
  (Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹

/-- The defining formula for the precision-form Gauss–Markov operator holds for any real
design and noise covariance matrices of the indicated sizes. -/
theorem gaussMarkovOperator_def (K : Matrix m n ℝ) (C_N : Matrix m m ℝ) :
    gaussMarkovOperator K C_N = (Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹ := by
  rfl

end

end LinearGaussian
