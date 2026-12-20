/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.GeneralizedJacobian.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Newton iteration with a generalized Jacobian

To solve `F(x) = 0` in Euclidean space, nonsmooth Newton iteration chooses
a nonsingular matrix from the generalized Jacobian of `F` at the current
iterate. It applies the inverse matrix to the residual and subtracts the
result from that iterate.

The module also expresses the selected matrices as invertible continuous
linear maps in the generalized Jacobian and gives the corresponding
operator form of the recurrence.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- The nonsmooth Newton update `x - V⁻¹(F x)` using the standard-basis action of the
totalized matrix inverse. -/
def nonsmoothNewtonStep (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  x - Matrix.toEuclideanLin V⁻¹ (F x)

/-- The nonsmooth Newton step subtracts the action of the inverse matrix `V⁻¹` on `F x`
from the current point `x`. -/
theorem nonsmoothNewtonStep_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin n) ℝ) :
    nonsmoothNewtonStep F x V = x - Matrix.toEuclideanLin V⁻¹ (F x) := rfl

/-- A nonsmooth Newton method for solving `F x = 0` records iterates `x_k` and nonsingular
matrices `V_k` from the matrix generalized Jacobian of `F` at `x_k`. The next iterate is
`x_(k + 1) = x_k - V_k⁻¹(F(x_k))`. Local Lipschitz regularity is imposed separately in
convergence results. -/
structure NonsmoothNewtonMethod (n : ℕ) where
  map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  selectedMatrix : ℕ → Matrix (Fin n) (Fin n) ℝ
  selectedMatrix_mem :
    ∀ k, selectedMatrix k ∈ generalizedJacobianMatrix map (iterate k)
  selectedMatrix_nonsingular :
    ∀ k, IsUnit (selectedMatrix k)
  iterate_succ :
    ∀ k,
      iterate (k + 1) =
        nonsmoothNewtonStep map (iterate k) (selectedMatrix k)

namespace NonsmoothNewtonMethod

/-- The sequence of recorded iterates of a nonsmooth Newton method. -/
def iterates (method : NonsmoothNewtonMethod n) : ℕ → EuclideanSpace ℝ (Fin n) :=
  method.iterate

/-- The initial point of a nonsmooth Newton method is its stage-`0` iterate. -/
abbrev initialPoint (method : NonsmoothNewtonMethod n) : EuclideanSpace ℝ (Fin n) := method.iterate 0

/-- The intrinsic generalized-Jacobian operator selected at stage `k`, obtained from the stored
matrix representative by the canonical Euclidean matrix/operator equivalence. -/
abbrev selectedOperator (method : NonsmoothNewtonMethod n) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  jacobianMapOfMatrix (method.selectedMatrix k)

/-- Evaluating the iterate sequence at stage `k` gives the recorded iterate `x_k`. -/
theorem iterates_apply (method : NonsmoothNewtonMethod n) (k : ℕ) :
    method.iterates k = method.iterate k := rfl

/-- The initial point is the recorded iterate at stage zero. -/
@[simp] theorem initialPoint_eq (method : NonsmoothNewtonMethod n) :
    method.initialPoint = method.iterate 0 := rfl

/-- The standard-basis matrix of the selected intrinsic operator is the recorded matrix. -/
@[simp] theorem jacobianMatrixOfMap_selectedOperator
    (method : NonsmoothNewtonMethod n) (k : ℕ) :
    jacobianMatrixOfMap (method.selectedOperator k) = method.selectedMatrix k := by
  simp [NonsmoothNewtonMethod.selectedOperator]

/-- At each stage `k`, the recorded matrix `V_k` belongs to the generalized Jacobian
`generalizedJacobianMatrix method.map (method.iterate k)`. -/
theorem selectedMatrix_mem_at (method : NonsmoothNewtonMethod n) (k : ℕ) :
    method.selectedMatrix k ∈ generalizedJacobianMatrix method.map (method.iterate k) :=
  method.selectedMatrix_mem k

/-- At each stage `k`, the recorded matrix `V_k` is the standard-basis matrix of some
generalized-Jacobian map at the current iterate. -/
theorem exists_selectedJacobianMap
    (method : NonsmoothNewtonMethod n) (k : ℕ) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      A ∈ generalizedJacobian method.map (method.iterate k) ∧
        jacobianMatrixOfMap A = method.selectedMatrix k := by
  rcases
      (mem_generalizedJacobianMatrix_iff
        method.map (method.iterate k) (method.selectedMatrix k)).1
        (method.selectedMatrix_mem_at k) with
    ⟨A, hA, hMatrix⟩
  exact ⟨A, hA, hMatrix⟩

/-- At each stage `k`, the recorded matrix `V_k` is nonsingular. -/
theorem selectedMatrix_nonsingular_at (method : NonsmoothNewtonMethod n) (k : ℕ) :
    IsUnit (method.selectedMatrix k) :=
  method.selectedMatrix_nonsingular k

/-- At each stage `k`, the intrinsic selected operator belongs to the generalized Jacobian
`generalizedJacobian method.map (method.iterate k)`. -/
theorem selectedOperator_mem_at (method : NonsmoothNewtonMethod n) (k : ℕ) :
    method.selectedOperator k ∈ generalizedJacobian method.map (method.iterate k) := by
  rcases method.exists_selectedJacobianMap k with ⟨A, hA, hEq⟩
  have h_selected : method.selectedOperator k = A := by
    rw [NonsmoothNewtonMethod.selectedOperator, ← hEq, jacobianMapOfMatrix_jacobianMatrixOfMap]
  simpa [h_selected] using hA

private theorem selectedOperator_inverse_comp_identities
    (method : NonsmoothNewtonMethod n) (k : ℕ) :
    (method.selectedOperator k ∘L jacobianMapOfMatrix (method.selectedMatrix k)⁻¹ =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∧
    (jacobianMapOfMatrix (method.selectedMatrix k)⁻¹ ∘L method.selectedOperator k =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  have hdet := (method.selectedMatrix k).isUnit_iff_isUnit_det.mp
    (method.selectedMatrix_nonsingular_at k)
  unfold selectedOperator
  constructor
  · rw [← jacobianMapOfMatrix_mul, Matrix.mul_nonsing_inv _ hdet, jacobianMapOfMatrix_one]
  · rw [← jacobianMapOfMatrix_mul, Matrix.nonsing_inv_mul _ hdet, jacobianMapOfMatrix_one]

/-- At each stage `k`, the intrinsic selected operator is invertible. -/
theorem selectedOperator_isInvertible_at (method : NonsmoothNewtonMethod n) (k : ℕ) :
    (method.selectedOperator k).IsInvertible := by
  obtain ⟨hRight, hLeft⟩ := selectedOperator_inverse_comp_identities method k
  exact ContinuousLinearMap.IsInvertible.of_inverse hRight hLeft

/-- The inverse of the selected operator is represented by the inverse of the selected
nonsingular matrix. -/
@[simp] theorem selectedOperator_inverse_eq
    (method : NonsmoothNewtonMethod n) (k : ℕ) :
    (method.selectedOperator k).inverse = jacobianMapOfMatrix (method.selectedMatrix k)⁻¹ := by
  obtain ⟨hRight, hLeft⟩ := selectedOperator_inverse_comp_identities method k
  exact ContinuousLinearMap.inverse_eq hRight hLeft

/-- The recorded iterate sequence satisfies the nonsmooth Newton update
`x_(k + 1) = x_k - V_k⁻¹(F(x_k))`. -/
theorem iterate_succ_eq (method : NonsmoothNewtonMethod n) (k : ℕ) :
    method.iterate (k + 1) =
      nonsmoothNewtonStep method.map (method.iterate k) (method.selectedMatrix k) :=
  method.iterate_succ k

end NonsmoothNewtonMethod
