/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Real eigenvalues under complexification

A real eigenvalue of a matrix multiplication endomorphism belongs to the complex
spectrum of the same matrix with its entries cast to ℂ, since the characteristic
polynomial and its roots are preserved by the cast. If that complex spectrum is
contained in the real image of a closed interval, every real eigenvalue lies in the
interval.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 5.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real eigenvalue of a matrix multiplication endomorphism belongs to the
complex spectrum of the entrywise complexification of the matrix. -/
theorem ofReal_mem_complexSpectrum_of_hasEigenvalue
    {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    (μ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  have hμSpec : μ ∈ spectrum ℝ A := by
    rw [← Matrix.spectrum_toLin']
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμSpec).map

/-- If the complex spectrum of a real matrix lies in the real image of a closed
interval, every real eigenvalue of its multiplication endomorphism lies in that interval. -/
theorem hasEigenvalue_mem_Icc_of_complexSpectrum_subset
    {A : Matrix ι ι ℝ} {lambdaMin lambdaMax μ : ℝ}
    (hSpectrum : spectrum ℂ (A.map (algebraMap ℝ ℂ)) ⊆
      (Complex.ofReal '' Set.Icc lambdaMin lambdaMax : Set ℂ))
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    μ ∈ Set.Icc lambdaMin lambdaMax := by
  obtain ⟨x, hx, hxμ⟩ := hSpectrum (ofReal_mem_complexSpectrum_of_hasEigenvalue hμ)
  exact (Complex.ofReal_injective hxμ) ▸ hx

end Matrix
