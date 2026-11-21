/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ReasLib.Analysis.InverseProblems.SpectralFilter

@[expose] public section

noncomputable section

namespace Matrix

universe u v

variable {m : Type u} [Fintype m]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- The Tikhonov quadratic objective is the squared Euclidean residual
`‖K.toEuclideanLin f - d‖ ^ 2` plus the weighted squared norm `α * ‖f‖ ^ 2`. -/
def tikhonovObjective (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (f : EuclideanSpace ℝ n) : ℝ :=
  ‖K.toEuclideanLin f - d‖ ^ 2 + α * ‖f‖ ^ 2

/-- The Tikhonov objective equals the squared Euclidean residual plus `α` times
the squared Euclidean norm of the candidate vector. -/
theorem tikhonovObjective_def (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (f : EuclideanSpace ℝ n) :
    tikhonovObjective K d α f = ‖K.toEuclideanLin f - d‖ ^ 2 + α * ‖f‖ ^ 2 := by
  -- This companion theorem just unfolds the quadratic objective.
  rfl

/-- A vector is a variational Tikhonov solution when it minimizes the Tikhonov
objective over the whole Euclidean space. -/
def IsTikhonovMinimizer (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (f : EuclideanSpace ℝ n) : Prop :=
  IsMinOn (tikhonovObjective K d α) Set.univ f

/-- A vector is a Tikhonov minimizer if and only if it minimizes the Tikhonov
objective on `Set.univ`. -/
theorem isTikhonovMinimizer_iff (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (f : EuclideanSpace ℝ n) :
    IsTikhonovMinimizer K d α f ↔ IsMinOn (tikhonovObjective K d α) Set.univ f := by
  -- This iff is the proposition-valued definition written explicitly.
  rfl

end Matrix

namespace Tikhonov

open scoped Matrix

universe u v

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- The finite-dimensional Tikhonov reconstruction
`((Kᵀ * K + α • 1)⁻¹ * Kᵀ) d`. -/
def reconstruction (K : Matrix m n ℝ) (α : ℝ) (d : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  Matrix.toEuclideanLin ((Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ) d

/-- The Tikhonov reconstruction applies `(Kᵀ * K + α • 1)⁻¹ * Kᵀ` to the datum
`d`. The total matrix inverse is zero when the shifted Gram matrix is singular. -/
theorem reconstruction_eq (K : Matrix m n ℝ) (α : ℝ) (d : EuclideanSpace ℝ m) :
    reconstruction K α d =
      Matrix.toEuclideanLin ((Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ) d := by
  simp [reconstruction]

/-- The discrepancy functional `D(α) = ‖K f_α - d‖` for Tikhonov reconstruction. -/
def discrepancy (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) : ℝ :=
  ‖K.toEuclideanLin (reconstruction K α d) - d‖

/-- The discrepancy at `α` equals the Euclidean norm of the residual obtained by
applying `K` to the Tikhonov reconstruction and subtracting the datum `d`. -/
theorem discrepancy_eq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    discrepancy K d α = ‖K.toEuclideanLin (reconstruction K α d) - d‖ := by
  simp [discrepancy]

/-- The discrepancy-principle parameter chosen from the unique nonnegative
solution of `discrepancy K d α = δ`. -/
def discrepancyParam (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (δ : ℝ)
    (h_existsUnique : ∃! α : ℝ, α ∈ Set.Ici 0 ∧ discrepancy K d α = δ) : ℝ :=
  Classical.choose h_existsUnique

/-- The parameter chosen from the unique nonnegative solution is nonnegative
and has discrepancy `δ`. -/
theorem discrepancyParam_spec (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (δ : ℝ)
    (h_existsUnique : ∃! α : ℝ, α ∈ Set.Ici 0 ∧ discrepancy K d α = δ) :
    discrepancyParam K d δ h_existsUnique ∈ Set.Ici 0 ∧
      discrepancy K d (discrepancyParam K d δ h_existsUnique) = δ := by
  simpa [discrepancyParam] using (Classical.choose_spec h_existsUnique).1

/-- The Tikhonov operator matrix `(Kᵀ * K + α • 1)⁻¹ * Kᵀ`. -/
def operator (K : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  (Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ

/-- The defining formula for `Tikhonov.operator`. -/
theorem operator_def (K : Matrix n n ℝ) (α : ℝ) :
    operator K α = (Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ := by
  simp [operator]

/-- Under an orthogonal SVD `K = U * Matrix.diagonal s * Vᵀ` and `0 < α`, the
Tikhonov operator matrix agrees with the diagonal spectral-filter representation. -/
theorem operator_eq_svdFilter
    (K U V : Matrix n n ℝ) (s : n → ℝ) (α : ℝ)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    operator K α =
      V * Matrix.diagonal (fun i ↦ SpectralFilter.tikhonov α (s i ^ 2) / s i) * Uᵀ := by
  let diagSq : n → ℝ := fun i ↦ s i ^ 2
  let diagShift : n → ℝ := fun i ↦ s i ^ 2 + α
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hV
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  have hKt :
      Kᵀ = V * Matrix.diagonal s * Uᵀ := by
    rw [hK]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hGram :
      Kᵀ * K = V * Matrix.diagonal diagSq * Vᵀ := by
    -- Compute the source-space Gramian in the right singular basis.
    calc
      Kᵀ * K = (V * Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) := by
        rw [hKt, hK]
      _ = V * (Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal s * Matrix.diagonal s) * Vᵀ := by
        simp only [hUtU, Matrix.mul_one]
      _ = V * Matrix.diagonal diagSq * Vᵀ := by
        simp only [Matrix.diagonal_mul_diagonal, diagSq, pow_two]
  have hScalar :
      α • (1 : Matrix n n ℝ) = V * Matrix.diagonal (fun _ : n ↦ α) * Vᵀ := by
    -- Reinsert the identity as `V * Vᵀ` so the scalar shift uses the same basis.
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
  have hShift :
      Kᵀ * K + α • (1 : Matrix n n ℝ) = V * Matrix.diagonal diagShift * Vᵀ := by
    -- The shifted Gramian stays diagonal in the right singular basis.
    calc
      Kᵀ * K + α • (1 : Matrix n n ℝ)
          = V * Matrix.diagonal diagSq * Vᵀ + V * Matrix.diagonal (fun _ : n ↦ α) * Vᵀ := by
              rw [hGram, hScalar]
      _ = V * (Matrix.diagonal diagSq + Matrix.diagonal (fun _ : n ↦ α)) * Vᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = V * Matrix.diagonal diagShift * Vᵀ := by
            rw [Matrix.diagonal_add]
  have hDiagInv :
      Matrix.diagonal diagShift * Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) = 1 := by
    -- Positive diagonal entries invert coordinatewise.
    calc
      Matrix.diagonal diagShift * Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) =
          Matrix.diagonal (fun _ : n ↦ (1 : ℝ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        apply congrArg (fun f : n → ℝ ↦ Matrix.diagonal f)
        funext i
        have hshift_pos : 0 < diagShift i := add_pos_of_nonneg_of_pos (sq_nonneg _) hα_pos
        exact mul_inv_cancel₀ hshift_pos.ne'
      _ = 1 := Matrix.diagonal_one
  have hShiftInv :
      (Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ =
        V * Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) * Vᵀ := by
    -- The inverse of an orthogonal diagonalization is the same basis with reciprocal diagonal.
    rw [hShift]
    apply Matrix.inv_eq_right_inv
    calc
      (V * Matrix.diagonal diagShift * Vᵀ) *
          (V * Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) * Vᵀ)
          = V *
              (Matrix.diagonal diagShift * (Vᵀ * V) *
                Matrix.diagonal (fun i ↦ (diagShift i)⁻¹)) *
              Vᵀ := by
                simp only [Matrix.mul_assoc]
      _ = V *
            (Matrix.diagonal diagShift *
              Matrix.diagonal (fun i ↦ (diagShift i)⁻¹)) *
            Vᵀ := by
              simp only [hVtV, Matrix.mul_one]
      _ = V * 1 * Vᵀ := by rw [hDiagInv]
      _ = 1 := by simp [hVVt]
  have hCoeffDiag :
      Matrix.diagonal (fun i ↦ (diagShift i)⁻¹ * s i) =
        Matrix.diagonal (fun i ↦ SpectralFilter.tikhonov α (s i ^ 2) / s i) := by
    -- Normalize the diagonal coefficient to the scalar Tikhonov filter spelling.
    apply congrArg (fun f : n → ℝ ↦ Matrix.diagonal f)
    funext i
    rw [SpectralFilter.tikhonov_sq_div_eq_ratio, div_eq_mul_inv]
    exact mul_comm _ _
  -- Multiply the reciprocal shifted Gramian by `Kᵀ` and cancel the orthogonal middle factor.
  calc
    operator K α
        = (V * Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) * Vᵀ) *
            (V * Matrix.diagonal s * Uᵀ) := by
              rw [operator_def, hShiftInv, hKt]
    _ = V * (Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) * (Vᵀ * V) * Matrix.diagonal s) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun i ↦ (diagShift i)⁻¹) * Matrix.diagonal s) * Uᵀ := by
          simp only [hVtV, Matrix.mul_one]
    _ = V * Matrix.diagonal (fun i ↦ (diagShift i)⁻¹ * s i) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
    _ = V * Matrix.diagonal (fun i ↦ SpectralFilter.tikhonov α (s i ^ 2) / s i) * Uᵀ := by
          rw [hCoeffDiag]

/-- Applying the SVD/filter representation of `Tikhonov.operator` to a data vector in
`EuclideanSpace` under the regularization condition `0 < α`. -/
theorem operator_apply_eq_svdFilter
    (K U V : Matrix n n ℝ) (s : n → ℝ) (α : ℝ) (d : EuclideanSpace ℝ n)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Matrix.toEuclideanLin (operator K α) d =
      Matrix.toEuclideanLin
        (V * Matrix.diagonal (fun i ↦ SpectralFilter.tikhonov α (s i ^ 2) / s i) * Uᵀ) d := by
  -- Apply the matrix identity from `operator_eq_svdFilter` to the chosen data vector.
  simpa using congrArg (fun M ↦ Matrix.toEuclideanLin M d)
    (operator_eq_svdFilter K U V s α hα_pos hU hV hK)

/-- For an orthogonal factorization `K = U * Matrix.diagonal s * Vᵀ` and positive
regularization `α`, the Tikhonov operator on `d` applies `Uᵀ`, then the diagonal
filter with coefficients `s i / (s i ^ 2 + α)`, then `V`. -/
theorem operator_apply_eq_svdRatio
    (K U V : Matrix n n ℝ) (s : n → ℝ) (α : ℝ) (d : EuclideanSpace ℝ n)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Matrix.toEuclideanLin (operator K α) d =
      Matrix.toEuclideanLin
        (V * Matrix.diagonal (fun i ↦ s i / (s i ^ 2 + α)) * Uᵀ) d := by
  simpa only [SpectralFilter.tikhonov_sq_div_eq_ratio] using
    operator_apply_eq_svdFilter K U V s α d hα_pos hU hV hK

end Tikhonov
