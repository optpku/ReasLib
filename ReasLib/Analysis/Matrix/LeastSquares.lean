/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Matrix.Pseudoinverse
import ReasLib.Analysis.InnerProductSpace.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr

/-!
# Matrix least squares

A positive definite weight defines a weighted residual norm and the
associated minimization problem. The ordinary reconstruction is the
action of the inverse-Gram operator `(Kᵀ K)⁻¹ Kᵀ`. For complex matrices,
least-squares solutions are precisely the vectors whose image is the
orthogonal projection of the data onto the matrix range. The
pseudoinverse picks the unique solution of smallest Euclidean norm.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4 (real residual objectives and reconstruction).
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 1 (minimal least squares).
-/

public section

noncomputable section

open scoped Matrix

namespace LeastSquares

universe u v

section WeightedResidual

variable {m : Type u} {n : Type v}
variable [Fintype m] [Fintype n] [DecidableEq n]

/-- The weighted residual objective `Matrix.energyNorm W hW (K.toEuclideanLin x - y)` for a
positive-definite weight matrix `W`. -/
@[expose] def weightedResidualObjective (K : Matrix m n ℝ) (W : Matrix m m ℝ) (hW : W.PosDef)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : ℝ :=
  Matrix.energyNorm W hW (K.toEuclideanLin x - y)

/-- The weighted residual objective equals the energy norm of `K.toEuclideanLin x - y`
for the positive-definite weight `W`. -/
theorem weightedResidualObjective_def (K : Matrix m n ℝ) (W : Matrix m m ℝ) (hW : W.PosDef)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedResidualObjective K W hW y x = Matrix.energyNorm W hW (K.toEuclideanLin x - y) :=
  rfl

/-- A vector is a weighted least-squares solution when it minimizes
`weightedResidualObjective K W hW y` on `Set.univ`. -/
@[expose] def IsWeightedLeastSquaresSolution (K : Matrix m n ℝ) (W : Matrix m m ℝ) (hW : W.PosDef)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : Prop :=
  IsMinOn (weightedResidualObjective K W hW y) Set.univ x

/-- Weighted least-squares solutionhood is equivalent to global minimization of the
weighted residual objective over the Euclidean parameter space. -/
theorem IsWeightedLeastSquaresSolution_iff (K : Matrix m n ℝ) (W : Matrix m m ℝ)
    (hW : W.PosDef)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsWeightedLeastSquaresSolution K W hW y x ↔
      IsMinOn (weightedResidualObjective K W hW y) Set.univ x :=
  Iff.rfl

end WeightedResidual

section OrdinaryLeastSquares

variable {m : Type u} {n : Type v}
variable [Fintype m] [Fintype n] [DecidableEq n]

/-- The ordinary least-squares operator matrix `(Kᵀ * K)⁻¹ * Kᵀ`. -/
@[expose] def ordinaryOperator (K : Matrix m n ℝ) : Matrix n m ℝ :=
  (Kᵀ * K)⁻¹ * Kᵀ

/-- The ordinary least-squares operator equals the total inverse of the Gramian
`Kᵀ * K` multiplied by `Kᵀ`. -/
theorem ordinaryOperator_def (K : Matrix m n ℝ) :
    ordinaryOperator K = (Kᵀ * K)⁻¹ * Kᵀ :=
  rfl

end OrdinaryLeastSquares

section OrdinarySolution

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- The ordinary least-squares reconstruction applies the inverse-Gram operator
`(Kᵀ * K)⁻¹ * Kᵀ` to the Euclidean data vector. The operator is defined for every
design matrix using the total matrix inverse. -/
@[expose] def ordinarySolution (K : Matrix m n ℝ) (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  Matrix.toEuclideanLin (ordinaryOperator K) y

/-- The ordinary least-squares reconstruction equals the Euclidean linear action
of `ordinaryOperator K` on the data vector. -/
theorem ordinarySolution_eq (K : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    ordinarySolution K y = Matrix.toEuclideanLin (ordinaryOperator K) y :=
  rfl

end OrdinarySolution

end LeastSquares

namespace Matrix

variable {m n : Type} [Fintype m] [Fintype n]

open Classical in
/-- The residual norm `x ↦ ‖A x - b‖` for the linear least-squares problem `A x = b`. -/
@[expose] def leastSquaresResidual (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) (x : EuclideanSpace ℂ n) :
    ℝ :=
  ‖Matrix.toEuclideanLin A x - b‖

/-- A least-squares solution of `Matrix.toEuclideanLin A x = b` is a global minimizer of the
residual norm. -/
abbrev IsLeastSquaresSolution (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m)
    (x : EuclideanSpace ℂ n) : Prop :=
  IsMinOn (leastSquaresResidual A b) Set.univ x

/-- The set of all least-squares solutions of `Matrix.toEuclideanLin A x = b`. -/
@[expose] def leastSquaresSolutionSet (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    Set (EuclideanSpace ℂ n) :=
  {x | IsLeastSquaresSolution A b x}

/-- A minimal least-squares solution is a least-squares solution of minimal Euclidean norm among
all least-squares solutions. -/
abbrev IsMinimalLeastSquaresSolution (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m)
    (x : EuclideanSpace ℂ n) : Prop :=
  IsLeastSquaresSolution A b x ∧
    IsMinOn (fun z : EuclideanSpace ℂ n ↦ ‖z‖) (leastSquaresSolutionSet A b) x

open Classical in
/-- A vector is a least-squares solution exactly when its image under `Matrix.toEuclideanLin A`
is the orthogonal projection of `b` onto the range. -/
theorem isLeastSquaresSolution_iff_image_eq_rangeProjection
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) (x : EuclideanSpace ℂ n) :
    IsLeastSquaresSolution A b x ↔
      Matrix.toEuclideanLin A x =
        (Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b := by
  let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := A.toEuclideanLin
  let K := T.toContinuousLinearMap
  have hresidual : IsLeastSquaresSolution A b x ↔ b - T x ∈ T.rangeᗮ := by
    change K.IsLeastSquaresSolution b x ↔ b - K x ∈ K.rangeᗮ
    exact K.isLeastSquaresSolution_iff_residual_mem_rangeOrthogonal b x
  rw [hresidual]
  change b - T x ∈ T.rangeᗮ ↔ T x = T.range.starProjection b
  constructor
  · intro h
    exact (T.range.eq_starProjection_of_mem_orthogonal ⟨x, rfl⟩ h).symm
  · intro h
    rw [h]
    exact Submodule.sub_starProjection_mem_orthogonal b

open Classical in
/-- Every least-squares solution differs from
`Matrix.pseudoinverseMulVec A b` by an element of the kernel of `Matrix.toEuclideanLin A`. -/
lemma sub_pseudoinverseMulVec_mem_ker_of_isLeastSquaresSolution
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) {x : EuclideanSpace ℂ n}
    (hx : IsLeastSquaresSolution A b x) :
    x - Matrix.pseudoinverseMulVec A b ∈ (Matrix.toEuclideanLin A).ker := by
  have hxProj :=
    (isLeastSquaresSolution_iff_image_eq_rangeProjection A b x).mp hx
  have h0 :
      Matrix.toEuclideanLin A (x - Matrix.pseudoinverseMulVec A b) = 0 := by
    -- Both vectors have the same image, so their difference lands in the kernel.
    rw [LinearMap.map_sub, hxProj, toEuclideanLin_pseudoinverseMulVec_eq_range_projection]
    simp
  exact LinearMap.mem_ker.2 h0

open Classical in
/-- Among all least-squares solutions, the pseudoinverse
solution has the smallest Euclidean norm. -/
lemma norm_pseudoinverseMulVec_le_of_isLeastSquaresSolution
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) {x : EuclideanSpace ℂ n}
    (hx : IsLeastSquaresSolution A b x) :
    ‖Matrix.pseudoinverseMulVec A b‖ ≤ ‖x‖ := by
  let x0 := Matrix.pseudoinverseMulVec A b
  have hker :
      x - x0 ∈ (Matrix.toEuclideanLin A).ker :=
    sub_pseudoinverseMulVec_mem_ker_of_isLeastSquaresSolution A b hx
  have horth :
      x0 ∈ (Matrix.toEuclideanLin A).kerᗮ :=
    pseudoinverseMulVec_mem_orthogonal_kernel A b
  have hinner :
      inner ℂ x0 (x - x0) = 0 := by
    exact Submodule.inner_left_of_mem_orthogonal hker horth
  have hdecomp : x0 + (x - x0) = x := by rw [add_comm x0, sub_add_cancel]
  have hpyth :
      ‖x‖ ^ 2 = ‖x0‖ ^ 2 + ‖x - x0‖ ^ 2 := by
    -- Decompose `x` into orthogonal kernel and kernel-complement parts.
    simpa only [pow_two, hdecomp] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x0 (x - x0) hinner
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖x0‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [hpyth]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The pseudoinverse image `A⁺ b = Matrix.pseudoinverseMulVec A b` is a minimal least-squares
solution of `Matrix.toEuclideanLin A x = b`. -/
theorem pseudoinverseMulVec_isMinimalLeastSquaresSolution
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    IsMinimalLeastSquaresSolution A b (Matrix.pseudoinverseMulVec A b) := by
  constructor
  · -- The pseudoinverse image has the projected range image, so it is least-squares optimal.
    exact
      (isLeastSquaresSolution_iff_image_eq_rangeProjection
        A b (Matrix.pseudoinverseMulVec A b)).2
        (toEuclideanLin_pseudoinverseMulVec_eq_range_projection A b)
  · -- Any least-squares solution has norm at least that of the pseudoinverse image.
    intro z hz
    exact norm_pseudoinverseMulVec_le_of_isLeastSquaresSolution A b hz

open Classical in
/-- For `A ∈ ℂ^(m × n)` and `b ∈ ℂ^m`, a vector `x` equals
`Matrix.pseudoinverseMulVec A b = A⁺ b` if and only if it is a least-squares solution of
`Matrix.toEuclideanLin A x = b` with minimal Euclidean norm among all least-squares solutions. -/
theorem eq_pseudoinverseMulVec_iff_isMinimalLeastSquaresSolution
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m)
    (x : EuclideanSpace ℂ n) :
    x = Matrix.pseudoinverseMulVec A b ↔ IsMinimalLeastSquaresSolution A b x :=
  by
    constructor
    · intro hx
      -- The forward direction is the already-proved minimality of the pseudoinverse image.
      simpa [hx] using pseudoinverseMulVec_isMinimalLeastSquaresSolution A b
    · intro hx
      rcases hx with ⟨hxLeast, hxMinNorm⟩
      have hxMinNorm' := isMinOn_iff.mp hxMinNorm
      have hx0Minimal := pseudoinverseMulVec_isMinimalLeastSquaresSolution A b
      have hnorm_ge :
          ‖Matrix.pseudoinverseMulVec A b‖ ≤ ‖x‖ :=
        norm_pseudoinverseMulVec_le_of_isLeastSquaresSolution A b hxLeast
      have hnorm_le :
          ‖x‖ ≤ ‖Matrix.pseudoinverseMulVec A b‖ :=
        hxMinNorm' (Matrix.pseudoinverseMulVec A b) hx0Minimal.1
      have hnorm_eq :
          ‖x‖ = ‖Matrix.pseudoinverseMulVec A b‖ :=
        le_antisymm hnorm_le hnorm_ge
      let x0 := Matrix.pseudoinverseMulVec A b
      have hker :
          x - x0 ∈ (Matrix.toEuclideanLin A).ker :=
        sub_pseudoinverseMulVec_mem_ker_of_isLeastSquaresSolution A b hxLeast
      have horth :
          x0 ∈ (Matrix.toEuclideanLin A).kerᗮ :=
        pseudoinverseMulVec_mem_orthogonal_kernel A b
      have hinner :
          inner ℂ x0 (x - x0) = 0 := by
        exact Submodule.inner_left_of_mem_orthogonal hker horth
      have hdecomp : x0 + (x - x0) = x := by rw [add_comm x0, sub_add_cancel]
      have hpyth :
          ‖x‖ ^ 2 = ‖x0‖ ^ 2 + ‖x - x0‖ ^ 2 := by
        -- The orthogonal decomposition determines the norm of the kernel component.
        simpa only [pow_two, hdecomp] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x0 (x - x0) hinner
      have hnorm_sq_eq : ‖x‖ ^ 2 = ‖x0‖ ^ 2 := by
        exact congrArg (fun t : ℝ => t ^ 2) hnorm_eq
      have hzeroNorm : ‖x - x0‖ = 0 := by
        have hsq : ‖x0‖ ^ 2 + ‖x - x0‖ ^ 2 = ‖x0‖ ^ 2 + 0 := by
          rw [add_zero, ← hpyth, hnorm_sq_eq]
        exact sq_eq_zero_iff.mp (add_left_cancel hsq)
      have hzero : x - x0 = 0 :=
        norm_eq_zero.1 hzeroNorm
      simpa [x0] using sub_eq_zero.1 hzero

end Matrix
