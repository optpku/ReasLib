/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PosSemidef.QuadraticForm

/-!
# Positive semidefinite functions on additive groups

A complex-valued function `φ` is positive semidefinite when every
finite matrix with entries `φ (xᵢ - xⱼ)` is positive semidefinite.
This is equivalent to requiring the quadratic sum against every complex
coefficient vector to be real and nonnegative.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

open scoped BigOperators ComplexOrder

/-- A complex-valued function on an additive group is positive semidefinite if all its finite
difference-kernel matrices are positive semidefinite. -/
@[expose] public def IsPositiveSemidefiniteFunction {G : Type*} [AddGroup G] (φ : G → ℂ) : Prop :=
  ∀ n (x : Fin n → G), (Matrix.of fun i j ↦ φ (x i - x j)).PosSemidef

/-- Expand the matrix quadratic form `star c ⬝ᵥ (A *ᵥ c)` into the
corresponding double sum. -/
private lemma quadraticForm_eq_doubleSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    dotProduct (star c) (A.mulVec c) = ∑ i, ∑ j, star (c i) * A i j * c j := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  exact Finset.sum_comm

/-- A finite difference-kernel matrix is positive semidefinite if its quadratic sums
are nonnegative in the complex order for every coefficient vector. -/
private lemma differenceKernelPosSemidef_ofQuadraticNonneg {G : Type*} [AddGroup G] {φ : G → ℂ}
    {n : ℕ} (x : Fin n → G)
    (h :
      ∀ c : Fin n → ℂ, 0 ≤ ∑ i, ∑ j, star (c i) * φ (x i - x j) * c j) :
    (Matrix.of fun i j ↦ φ (x i - x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · apply Matrix.isHermitian_of_nonneg_quadraticForm
    intro c
    simpa [quadraticForm_eq_doubleSum] using h c
  · intro c
    simpa [quadraticForm_eq_doubleSum] using h c

/-- A complex-valued function on an additive group is positive semidefinite exactly when all
finite quadratic sums
`∑_{i,j} \overline{c_i} φ(x_i - x_j) c_j` are nonnegative in `ℂ`, equivalently are real and
nonnegative. -/
public theorem isPositiveSemidefiniteFunction_iff_quadratic_sum_nonneg {G : Type*} [AddGroup G]
    {φ : G → ℂ} :
    IsPositiveSemidefiniteFunction φ ↔
      ∀ n (x : Fin n → G) (c : Fin n → ℂ),
        0 ≤ ∑ i, ∑ j, star (c i) * φ (x i - x j) * c j := by
  constructor
  · intro h n x c
    -- Rewrite positive semidefiniteness into nonnegativity of the matrix quadratic form.
    have hc := (h n x).dotProduct_mulVec_nonneg c
    simpa [quadraticForm_eq_doubleSum] using hc
  · intro h n x
    -- Repackage the textbook double-sum hypothesis as positivity of the kernel matrix.
    exact differenceKernelPosSemidef_ofQuadraticNonneg x (h n x)
