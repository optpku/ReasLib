/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Noise amplification trace

For a continuous linear reconstruction from a finite-dimensional real data space,
the noise-amplification trace is the trace of `R† ∘ R` on that space. When the
reconstruction is given by a rectangular real matrix, this is the trace of its
Gram matrix `Rᵀ * R`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

open scoped Matrix

namespace FilterRegularization

universe u v

variable {ι : Type u} [Fintype ι]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The noise-amplification term attached to a reconstruction operator `R` is the finite-dimensional
trace `trace (R† ∘ R)` on the data space. -/
@[expose]
def noiseAmplificationTrace (R : EuclideanSpace ℝ ι →L[ℝ] H) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((R.adjoint.comp R).toLinearMap)

/-- The noise-amplification trace equals the trace of `R.adjoint.comp R` on the data space. -/
theorem noiseAmplificationTrace_eq_trace_adjoint_comp
    (R : EuclideanSpace ℝ ι →L[ℝ] H) :
    noiseAmplificationTrace R =
      LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((R.adjoint.comp R).toLinearMap) := by
  rfl

/-- For a rectangular real reconstruction matrix `R`, the noise-amplification trace is the
trace of the Gram matrix `Rᵀ * R` on the data coordinates. -/
theorem noiseAmplificationTrace_toEuclideanLin_eq_trace
    {κ : Type v} [Fintype κ] [DecidableEq ι] [DecidableEq κ] (R : Matrix κ ι ℝ) :
    noiseAmplificationTrace R.toEuclideanLin.toContinuousLinearMap =
      Matrix.trace (Rᵀ * R) := by
  rw [noiseAmplificationTrace_eq_trace_adjoint_comp]
  change LinearMap.trace ℝ (EuclideanSpace ℝ ι)
    (R.toEuclideanLin.adjoint.comp R.toEuclideanLin) = _
  have hAdj : R.toEuclideanLin.adjoint = Rᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint R).symm
  have hMul : Rᵀ.toEuclideanLin.comp R.toEuclideanLin = (Rᵀ * R).toEuclideanLin :=
    (Matrix.toLpLin_mul_same (p := 2) Rᵀ R).symm
  rw [hAdj, hMul, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun ι ℝ).toBasis

end FilterRegularization
