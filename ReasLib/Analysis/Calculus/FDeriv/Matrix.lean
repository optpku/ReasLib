/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Matrices of Fréchet derivatives and forward differences

The Jacobian represents the real Fréchet derivative in chosen finite bases.
A forward-difference Jacobian uses a common step along the domain basis vectors.
Reconstructing a column of its error in the codomain basis gives the corresponding
directional difference quotient minus the derivative applied to that basis vector.

In standard Euclidean coordinates the Jacobian recovers the derivative as a
continuous linear map. The transposed Jacobian moves a codomain covector across
the Euclidean pairing, giving its evaluation on the derivative in a given direction.
-/

namespace EuclideanSpace

/-- The matrix of the total Fréchet derivative `fderiv ℝ F x` of a real Euclidean self-map
in the standard orthonormal basis. It is zero when `F` is not differentiable at `x`. -/
public noncomputable abbrev fderivMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ F x)

end EuclideanSpace
