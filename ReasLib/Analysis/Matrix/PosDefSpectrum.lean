/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.LinearAlgebra.Matrix.PosDef.SpectralForms

/-!
# Spectral coordinates for positive definite matrices

In an orthonormal eigenbasis of a real positive definite matrix, its
inverse is diagonal with reciprocal eigenvalues. In the same coordinates,
the squared Euclidean norm and the quadratic forms of the matrix and
its inverse are sums of squared coordinates with weights `1`, the
eigenvalues, and their reciprocals, respectively.

The general finite-index results live in
`ReasLib.LinearAlgebra.Matrix.PosDef.SpectralForms`. The specializations
here retain explicit matrix arguments for callers working with `Fin n`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

namespace Matrix.PosDef

open scoped BigOperators

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)

/-- In the orthonormal eigenbasis of a positive-definite real matrix `G`, the inverse
`G⁻¹` is diagonal with entries given by the reciprocals of the eigenvalues of `G`. -/
theorem star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary_fin :
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹) :=
  star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary hG

/-- In the orthonormal eigenbasis of a positive-definite real matrix `G`, the squared
coordinates expand the Euclidean norm squared and the quadratic forms of `G` and `G⁻¹`,
with weights given by one, the eigenvalues, and their reciprocals, respectively. -/
theorem quadraticForms_in_eigenbasis
    (x : Fin n → ℝ) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
    x ⬝ᵥ x = ∑ i, (y i)^2 ∧
      x ⬝ᵥ (G *ᵥ x) = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 ∧
      x ⬝ᵥ (G⁻¹ *ᵥ x) = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 :=
  quadratic_forms_in_eigenbasis hG x

end Matrix.PosDef
