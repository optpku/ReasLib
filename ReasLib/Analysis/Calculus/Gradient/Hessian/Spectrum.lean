/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

/-!
# The least Hessian eigenvalue and the Rayleigh quotient

The Rayleigh quotient of the Hessian is its quadratic value divided by the
squared norm of the direction. At a twice continuously differentiable point in a
nontrivial finite-dimensional real inner-product space, the Hessian has a least
eigenvalue. This eigenvalue bounds the Rayleigh quotient below in every nonzero direction.
In standard Euclidean coordinates, the operator and its matrix have the same
infimum of the real spectrum.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The infimum of the real spectrum of the intrinsic Hessian of `f` at `x`. If the Hessian
is self-adjoint and the space has positive dimension, this is its least eigenvalue.
In particular, twice continuous differentiability at `x` makes the Hessian self-adjoint. -/
abbrev hessianLeastEigenvalue (f : E → ℝ) (x : E) : ℝ :=
  sInf (spectrum ℝ (hessian f x))

/-- On real Euclidean space, the infimum of the real spectrum of the intrinsic Hessian agrees
with the infimum of the real spectrum of its standard-basis matrix. -/
theorem hessianLeastEigenvalue_eq_sInf_spectrum_hessianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianLeastEigenvalue f x = sInf (spectrum ℝ (ConvexAnalysis.hessian f x)) := by
  have hs := AlgEquiv.spectrum_eq (R := ℝ)
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv (ConvexAnalysis.hessian f x)
  rw [StarAlgEquiv.coe_toAlgEquiv, ConvexAnalysis.toEuclideanCLM_hessian, ← hessian_def] at hs
  exact congrArg sInf hs
