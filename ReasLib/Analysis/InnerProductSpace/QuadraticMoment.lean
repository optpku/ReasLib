/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Quadratic moment coordinates

The quadratic lift records both a vector and its outer product, with one
coordinate for every ordered pair of indices. The Riesz representative of a
continuous linear functional gives its vector and matrix coefficients.
Evaluating the functional on a lifted vector gives a linear term plus a
matrix quadratic form. Evaluating it on the moment with zero vector part
and matrix part equal to the identity divided by the dimension gives the
trace of the coefficient matrix divided by the dimension.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

noncomputable section

namespace QuadraticMoment

/-- The real Euclidean space of first and second moments in dimension `n`, with vector
coordinates and matrix coordinates indexed by all ordered pairs. -/
abbrev Space (n : ℕ) :=
  EuclideanSpace ℝ (Sum (Fin n) (Fin n × Fin n))

/-- The quadratic lift of a real vector `u` consists of `u` and its outer product,
whose coordinate at `(i, j)` is `u i * u j`. -/
def lift {n : ℕ} (u : Fin n → ℝ) : Space n :=
  WithLp.toLp 2 fun
    | Sum.inl i => u i
    | Sum.inr ij => u ij.1 * u ij.2

/-- The linear coefficients of `f` are the vector coordinates of its Riesz representative. -/
def linearCoeffs {n : ℕ} (f : StrongDual ℝ (Space n)) : Fin n → ℝ :=
  fun i ↦ (InnerProductSpace.toDual ℝ (Space n)).symm f (Sum.inl i)

/-- The quadratic coefficients of `f` are the ordered-pair coordinates of its Riesz
representative, arranged as a matrix. -/
def quadraticCoeffs {n : ℕ} (f : StrongDual ℝ (Space n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (InnerProductSpace.toDual ℝ (Space n)).symm f (Sum.inr (i, j))

/-- The normalized identity moment has zero vector coordinates and matrix coordinates equal to
the identity scaled by the real inverse of the dimension. -/
def normalizedIdentity (n : ℕ) : Space n :=
  WithLp.toLp 2 fun
    | Sum.inl _ => 0
    | Sum.inr ij => if ij.1 = ij.2 then (n : ℝ)⁻¹ else 0

/-- A continuous linear functional evaluated at the quadratic lift of `u` gives the sum of
its linear term and its matrix quadratic form at `u`. -/
theorem dual_apply_lift {n : ℕ} (f : StrongDual ℝ (Space n)) (u : Fin n → ℝ) :
    f (lift u) = linearCoeffs f ⬝ᵥ u + u ⬝ᵥ (quadraticCoeffs f *ᵥ u) := by
  calc
    f (lift u) = inner ℝ ((InnerProductSpace.toDual ℝ (Space n)).symm f) (lift u) := by
      rw [InnerProductSpace.toDual_symm_apply]
    _ = linearCoeffs f ⬝ᵥ u + u ⬝ᵥ (quadraticCoeffs f *ᵥ u) := by
      simp only [lift, linearCoeffs, quadraticCoeffs, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sum_type]
      apply congrArg₂ (fun a b ↦ a + b)
      · refine Finset.sum_congr rfl ?_
        intro i _
        ring
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring

/-- A continuous linear functional evaluated at the normalized identity moment gives the trace
of its quadratic coefficient matrix scaled by the real inverse of the dimension. -/
theorem dual_apply_normalizedIdentity {n : ℕ} (f : StrongDual ℝ (Space n)) :
    f (normalizedIdentity n) = (n : ℝ)⁻¹ * Matrix.trace (quadraticCoeffs f) := by
  calc
    f (normalizedIdentity n) =
        inner ℝ ((InnerProductSpace.toDual ℝ (Space n)).symm f) (normalizedIdentity n) := by
      rw [InnerProductSpace.toDual_symm_apply]
    _ = (n : ℝ)⁻¹ * Matrix.trace (quadraticCoeffs f) := by
      simp only [normalizedIdentity, quadraticCoeffs, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.trace, Matrix.diag_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · simp

end QuadraticMoment
