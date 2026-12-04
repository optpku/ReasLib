/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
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
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.PosDef
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Finite-dimensional Tikhonov regularization

For a real matrix `K`, the Tikhonov objective adds `α ‖f‖²` to the
squared residual `‖K f - d‖²`. At positive `α`, the reconstruction from
the shifted Gramian solves the normal equations and minimizes the
objective. For a square matrix with an orthogonal singular value
decomposition, the reconstruction scales the singular coordinates by
`s / (s² + α)`. The module also defines discrepancy-based parameter
choice when the target residual has a unique nonnegative solution.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 1.
-/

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

open scoped Matrix

/-- The Tikhonov objective expands into the quadratic form of the shifted Gramian
`Kᵀ * K + α • 1`, the mixed term `-2 * dotProduct f ((Kᵀ).toEuclideanLin d)`,
and the constant `‖d‖ ^ 2`. -/
theorem tikhonovObjective_eq_quadraticForm [DecidableEq m]
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) (f : EuclideanSpace ℝ n) :
    Matrix.tikhonovObjective K d α f =
      dotProduct f (((Kᵀ * K + α • (1 : Matrix n n ℝ))).toEuclideanLin f) -
        2 * dotProduct f ((Kᵀ).toEuclideanLin d) + ‖d‖ ^ 2 := by
  -- Move the forward action across the pairing in the mixed and quadratic terms.
  have hCross : inner ℝ (K.toEuclideanLin f) d = inner ℝ ((Kᵀ).toEuclideanLin d) f := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (dotProduct_toEuclideanLin_eq_transpose K d f).trans
        (dotProduct_comm (((Kᵀ).toEuclideanLin d).ofLp) f.ofLp)
  have hQuadratic : inner ℝ (K.toEuclideanLin f) (K.toEuclideanLin f) =
      inner ℝ ((Kᵀ * K).toEuclideanLin f) f := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_mul_apply]
      using (dotProduct_toEuclideanLin_eq_transpose K (K.toEuclideanLin f) f).trans
        (dotProduct_comm (((Kᵀ).toEuclideanLin (K.toEuclideanLin f)).ofLp) f.ofLp)
  -- Combine the Gramian term and the scalar Tikhonov penalty into one matrix action.
  have hAddApply : (Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin f =
      (Kᵀ * K).toEuclideanLin f + α • f := by
    simp only [toEuclideanLin, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply]
  -- Expand the residual norm and regroup the quadratic, mixed, and constant terms.
  have hInnerForm : tikhonovObjective K d α f =
      inner ℝ ((Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin f) f -
        2 * inner ℝ ((Kᵀ).toEuclideanLin d) f + ‖d‖ ^ 2 := by
    rw [tikhonovObjective_def, norm_sub_sq_real, hCross,
      ← real_inner_self_eq_norm_sq (K.toEuclideanLin f), hQuadratic,
      ← real_inner_self_eq_norm_sq f, hAddApply, inner_add_left, real_inner_smul_left]
    ring
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hInnerForm

/-- Under an orthogonal SVD `K = U * Matrix.diagonal s * Vᵀ`, the Tikhonov objective
expands in the singular-value coordinates `(Vᵀ).toEuclideanLin f` and `(Uᵀ).toEuclideanLin d`.
The quadratic term has weights `s i ^ 2 + α` and the mixed term has weights `s i`. -/
theorem tikhonovObjective_eq_svdCoordinates
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (f : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Matrix.tikhonovObjective K d α f =
      dotProduct ((Vᵀ).toEuclideanLin f)
          ((Matrix.diagonal (fun i ↦ s i ^ 2 + α)).toEuclideanLin ((Vᵀ).toEuclideanLin f)) -
        2 * dotProduct ((Vᵀ).toEuclideanLin f)
          ((Matrix.diagonal s).toEuclideanLin ((Uᵀ).toEuclideanLin d)) +
        ‖d‖ ^ 2 := by
  -- Move the outer factor `V` across the dot product in the shifted Gramian term.
  have hQuadratic :
      dotProduct f ((Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin f) =
        dotProduct ((Vᵀ).toEuclideanLin f)
          ((Matrix.diagonal (fun i ↦ s i ^ 2 + α)).toEuclideanLin ((Vᵀ).toEuclideanLin f)) := by
    rw [transpose_mul_self_add_smul_one_eq_svd_shift K U V s α hU hV hK,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      dotProduct_toEuclideanLin_eq_transpose]
  -- Transposing the factorization puts the same outer factor `V` in the mixed term.
  have hKt : Kᵀ = V * Matrix.diagonal s * Uᵀ := by
    rw [hK]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hCross : dotProduct f ((Kᵀ).toEuclideanLin d) =
      dotProduct ((Vᵀ).toEuclideanLin f)
        ((Matrix.diagonal s).toEuclideanLin ((Uᵀ).toEuclideanLin d)) := by
    rw [hKt, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      dotProduct_toEuclideanLin_eq_transpose]
  rw [tikhonovObjective_eq_quadraticForm, hQuadratic, hCross]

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
  let diagShift : n → ℝ := fun i ↦ s i ^ 2 + α
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hV
  have hKt :
      Kᵀ = V * Matrix.diagonal s * Uᵀ := by
    rw [hK]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hShift :
      Kᵀ * K + α • (1 : Matrix n n ℝ) = V * Matrix.diagonal diagShift * Vᵀ :=
    Matrix.transpose_mul_self_add_smul_one_eq_svd_shift K U V s α hU hV hK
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

/-- Under an orthogonal SVD `K = U * Matrix.diagonal s * Vᵀ` and `0 < α`,
the Tikhonov reconstruction applies `Uᵀ` to the data, scales each coordinate by
`s i / (s i ^ 2 + α)`, and then applies `V`. -/
theorem reconstruction_eq_svdRatio
    (K U V : Matrix n n ℝ) (s : n → ℝ) (α : ℝ) (d : EuclideanSpace ℝ n)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    reconstruction K α d =
      Matrix.toEuclideanLin
        (V * Matrix.diagonal (fun i ↦ s i / (s i ^ 2 + α)) * Uᵀ) d := by
  simpa only [reconstruction_eq, operator_def] using
    operator_apply_eq_svdRatio K U V s α d hα_pos hU hV hK

/-- At parameter zero, the reconstruction vanishes when the Gramian has nonunit determinant,
since the total inverse of a singular matrix is zero. -/
theorem reconstruction_zero_of_not_isUnit_gramian
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (hgram_not_unit : ¬ IsUnit ((Kᵀ * K).det)) :
    Tikhonov.reconstruction K 0 d = 0 := by
  -- At `α = 0`, the reconstruction matrix is `(Kᵀ K)⁻¹ Kᵀ`, so a singular
  -- Gramian makes the inverse matrix vanish.
  rw [Tikhonov.reconstruction_eq]
  have hzeroInv : (Kᵀ * K)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hgram_not_unit
  simp [hzeroInv]

/-- When the shifted domain Gramian is invertible, the Tikhonov reconstruction solves
the normal equation with right-hand side `Kᵀ d`. -/
theorem normalEquation
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (hA_det : IsUnit ((Kᵀ * K + α • (1 : Matrix n n ℝ)).det)) :
    (Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin
      (Tikhonov.reconstruction K α d) =
        (Kᵀ).toEuclideanLin d := by
  -- Apply the shifted Gramian to the explicit reconstruction formula and cancel the inverse.
  rw [Tikhonov.reconstruction_eq]
  calc
    (Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin
        (((Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ).toEuclideanLin d)
        = ((Kᵀ * K + α • (1 : Matrix n n ℝ)) *
            ((Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ)).toEuclideanLin d := by
              simpa using
                Matrix.toEuclideanLin_mul_apply
                  (Kᵀ * K + α • (1 : Matrix n n ℝ))
                  (((Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ)) d
    _ = (Kᵀ).toEuclideanLin d := by
          rw [Matrix.mul_nonsing_inv_cancel_left
            (Kᵀ * K + α • (1 : Matrix n n ℝ)) Kᵀ hA_det]

/-- For a square forward matrix with invertible shifted domain Gramian, applying the shifted
data-space Gramian to the fitted data gives `K Kᵀ d`. -/
theorem dataNormalEquation
    (K : Matrix n n ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hA_det : IsUnit ((Kᵀ * K + α • (1 : Matrix n n ℝ)).det)) :
    (K * Kᵀ + α • (1 : Matrix n n ℝ)).toEuclideanLin
      (K.toEuclideanLin (Tikhonov.reconstruction K α d)) =
        (K * Kᵀ).toEuclideanLin d := by
  have hComm :
      (K * Kᵀ + α • (1 : Matrix n n ℝ)) * K =
        K * (Kᵀ * K + α • (1 : Matrix n n ℝ)) := by
    -- Reassociate the two matrix products so `K` sits on the outside.
    calc
      (K * Kᵀ + α • (1 : Matrix n n ℝ)) * K
          = (K * Kᵀ) * K + (α • (1 : Matrix n n ℝ)) * K := by
              rw [Matrix.add_mul]
      _ = K * (Kᵀ * K) + α • K := by
            simp [Matrix.mul_assoc]
      _ = K * (Kᵀ * K) + K * (α • (1 : Matrix n n ℝ)) := by
            simp
      _ = K * (Kᵀ * K + α • (1 : Matrix n n ℝ)) := by
            rw [Matrix.mul_add]
  -- Push `K` across the domain normal equation to move from solution space to data space.
  calc
    (K * Kᵀ + α • (1 : Matrix n n ℝ)).toEuclideanLin
        (K.toEuclideanLin (Tikhonov.reconstruction K α d))
        = Matrix.toEuclideanLin
            (((K * Kᵀ + α • (1 : Matrix n n ℝ)) * K))
            (Tikhonov.reconstruction K α d) := by
              simpa using
                (Matrix.toEuclideanLin_mul_apply
                  (K * Kᵀ + α • (1 : Matrix n n ℝ))
                  K
                  (Tikhonov.reconstruction K α d))
    _ = Matrix.toEuclideanLin
          (K * (Kᵀ * K + α • (1 : Matrix n n ℝ)))
          (Tikhonov.reconstruction K α d) := by
            rw [hComm]
    _ = K.toEuclideanLin
          ((Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin
            (Tikhonov.reconstruction K α d)) := by
            rw [Matrix.toEuclideanLin_mul_apply]
    _ = K.toEuclideanLin ((Kᵀ).toEuclideanLin d) := by
          rw [Tikhonov.normalEquation K d α hA_det]
    _ = (K * Kᵀ).toEuclideanLin d := by
          rw [Matrix.toEuclideanLin_mul_apply]

/-- When the shifted domain Gramian is invertible, the Tikhonov objective equals its
value at the reconstruction plus a quadratic gap in the difference from the reconstruction.
The gap is nonnegative when the parameter is nonnegative. -/
theorem objective_gap_eq_reconstruction
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (hA_det : IsUnit ((Kᵀ * K + α • (1 : Matrix n n ℝ)).det))
    (f : EuclideanSpace ℝ n) :
    Matrix.tikhonovObjective K d α f =
      Matrix.tikhonovObjective K d α
        (Tikhonov.reconstruction K α d) +
      ‖K.toEuclideanLin (f - Tikhonov.reconstruction K α d)‖ ^ 2 +
      α * ‖f - Tikhonov.reconstruction K α d‖ ^ 2 := by
  let r := Tikhonov.reconstruction K α d
  let h := f - r
  -- Expand the objective at `r + h` rather than at arbitrary `f`.
  have hf : f = r + h := by
    simp [h, r, sub_eq_add_neg, add_left_comm]
  -- Rewrite the residual into a translated coordinate centered at the reconstruction.
  have hres :
      K.toEuclideanLin f - d = (K.toEuclideanLin r - d) + K.toEuclideanLin h := by
    rw [hf, LinearMap.map_add]
    abel
  -- The normal equation kills the translated mixed term.
  have hcross :
      inner ℝ (K.toEuclideanLin r - d) (K.toEuclideanLin h) + α * inner ℝ r h = 0 := by
    have hEq : ((Kᵀ * K).toEuclideanLin r) + α • r = (Kᵀ).toEuclideanLin d := by
      have hNormal := Tikhonov.normalEquation K d α hA_det
      change (Kᵀ * K + α • (1 : Matrix n n ℝ)).toEuclideanLin r =
        (Kᵀ).toEuclideanLin d at hNormal
      simpa only [Matrix.toEuclideanLin, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply] using hNormal
    have hnormal : (Kᵀ).toEuclideanLin (K.toEuclideanLin r - d) + α • r = 0 := by
      rw [LinearMap.map_sub, Matrix.toEuclideanLin_mul_apply, sub_add_eq_add_sub, hEq, sub_self]
    have hinner := congrArg (fun x => inner ℝ h x) hnormal
    have hAdj : LinearMap.adjoint K.toEuclideanLin = (Kᵀ).toEuclideanLin := by
      simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint K).symm
    change inner ℝ h ((Kᵀ).toEuclideanLin (K.toEuclideanLin r - d) + α • r) =
      inner ℝ h (0 : EuclideanSpace ℝ n) at hinner
    rw [inner_add_right, real_inner_smul_right, inner_zero_right] at hinner
    rw [← hAdj, LinearMap.adjoint_inner_right] at hinner
    rwa [real_inner_comm (K.toEuclideanLin h) (K.toEuclideanLin r - d),
      real_inner_comm h r]
  -- Expand both quadratic norms and then eliminate the mixed term with `hcross`.
  calc
    Matrix.tikhonovObjective K d α f
        = ‖K.toEuclideanLin f - d‖ ^ 2 + α * ‖f‖ ^ 2 := by
            rw [Matrix.tikhonovObjective_def]
    _ = ‖(K.toEuclideanLin r - d) + K.toEuclideanLin h‖ ^ 2 + α * ‖r + h‖ ^ 2 := by
          rw [hres, hf]
    _ = (‖K.toEuclideanLin r - d‖ ^ 2 +
          2 * inner ℝ (K.toEuclideanLin r - d) (K.toEuclideanLin h) +
          ‖K.toEuclideanLin h‖ ^ 2) +
          α * (‖r‖ ^ 2 + 2 * inner ℝ r h + ‖h‖ ^ 2) := by
          rw [norm_add_sq_real, norm_add_sq_real]
    _ = (‖K.toEuclideanLin r - d‖ ^ 2 + α * ‖r‖ ^ 2) +
          ‖K.toEuclideanLin h‖ ^ 2 + α * ‖h‖ ^ 2 := by
          nlinarith [hcross]
    _ = Matrix.tikhonovObjective K d α r +
          ‖K.toEuclideanLin h‖ ^ 2 + α * ‖h‖ ^ 2 := by
          rw [Matrix.tikhonovObjective_def]
    _ = Matrix.tikhonovObjective K d α
          (Tikhonov.reconstruction K α d) +
          ‖K.toEuclideanLin (f - Tikhonov.reconstruction K α d)‖ ^ 2 +
          α * ‖f - Tikhonov.reconstruction K α d‖ ^ 2 := by
          simp [r, h]

/-- At a positive parameter, the explicit Tikhonov reconstruction minimizes the
Tikhonov objective over the whole Euclidean space. -/
theorem reconstruction_isMinimizer
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (hα_pos : 0 < α) :
    Matrix.IsTikhonovMinimizer K d α
      (Tikhonov.reconstruction K α d) := by
  rw [Matrix.isTikhonovMinimizer_iff, isMinOn_univ_iff]
  intro f
  -- Positive definiteness supplies the invertibility needed by the gap identity.
  have hA_posDef : (Kᵀ * K + α • (1 : Matrix n n ℝ)).PosDef := Matrix.posDef_transpose_mul_self_add_smul_one K α hα_pos
  have hA_det : IsUnit ((Kᵀ * K + α • (1 : Matrix n n ℝ)).det) := by
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA_posDef.isUnit
  -- The two gap terms are nonnegative, so the reconstruction minimizes the objective.
  rw [Tikhonov.objective_gap_eq_reconstruction K d α hA_det f]
  have hResidual : 0 ≤ ‖K.toEuclideanLin (f - Tikhonov.reconstruction K α d)‖ ^ 2 := sq_nonneg _
  have hPenalty : 0 ≤ α * ‖f - Tikhonov.reconstruction K α d‖ ^ 2 := by
    nlinarith [sq_nonneg ‖f - Tikhonov.reconstruction K α d‖, hα_pos]
  linarith

/-- Under an orthogonal SVD `K = U * Matrix.diagonal s * Vᵀ` and `0 < α`,
the explicit Tikhonov filter vector with coefficients `s i / (s i ^ 2 + α)`
minimizes the Tikhonov objective over the whole Euclidean space. -/
theorem svdRatio_isMinimizer
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Matrix.IsTikhonovMinimizer K d α
      (Matrix.toEuclideanLin
        (V * Matrix.diagonal (fun i ↦ s i / (s i ^ 2 + α)) * Uᵀ) d) := by
  rw [← reconstruction_eq_svdRatio K U V s α d hα_pos hU hV hK]
  exact reconstruction_isMinimizer K d α hα_pos

end Tikhonov
