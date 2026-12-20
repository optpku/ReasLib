/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Hessian
public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-!
# Hessian matrices in Euclidean space

The standard-basis matrix of the second Fréchet derivative represents the
Hessian bilinear form. For twice continuously differentiable functions this
matrix is symmetric, and its Euclidean operator norm equals the norm of the
second derivative.

The module also defines the Hessian matrix within a set. On an open convex
set, a twice continuously differentiable function is convex exactly when
this matrix is positive semidefinite at every point.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : ℕ}

/-- The bilinear Hessian of a real-valued function on real Euclidean space, written as a matrix
in the standard Euclidean basis. -/
def hessian_matrix (f : (EuclideanSpace ℝ (Fin n)) → ℝ) (x : (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix₂ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (bilinearIteratedFDerivTwo ℝ f x)

/-- Each entry of the Hessian matrix is the bilinear Hessian evaluated on the corresponding
standard Euclidean basis vectors. -/
theorem hessian_matrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessian_matrix f x i j = bilinearIteratedFDerivTwo ℝ f x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  exact LinearMap.toMatrix₂_apply _ _ _ _ _

/-- The `(i, j)` entry of the standard-basis bilinear Hessian matrix on real Euclidean
space is the inner product of the operator Hessian applied to the `i`th coordinate
unit vector with the `j`th coordinate unit vector. -/
theorem hessian_matrix_apply_eq_inner (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessian_matrix J f i j =
      inner ℝ (hessian J f (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single j (1 : ℝ)) := by
  rw [hessian_matrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  simpa [bilinearIteratedFDerivTwo] using
    (hessian_inner J f (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))).symm

/-- The Hessian matrix of a twice continuously differentiable real-valued function on real
Euclidean space is Hermitian. -/
theorem hessian_matrix_isHermitian (f : (EuclideanSpace ℝ (Fin n)) → ℝ) (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    (hessian_matrix f x).IsHermitian := by
  have hsymm : (bilinearIteratedFDerivTwo ℝ f x).IsSymm := by
    refine ⟨fun v w ↦ ?_⟩
    simpa [bilinearIteratedFDerivTwo] using
      (hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))).eq v w
  exact
    (LinearMap.isSymm_iff_isHermitian_toMatrix ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).mp
      hsymm

/-- The Hessian matrix of a convex twice continuously differentiable real-valued function on
real Euclidean space is positive semidefinite. -/
lemma hessianMatrix_posSemidef
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    (hessian_matrix f x).PosSemidef := by
  -- Transport positivity of the Hessian bilinear form to its standard-basis matrix.
  simpa [hessian_matrix] using
    (LinearMap.isPosSemidef_iff_posSemidef_toMatrix ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).1
      (hessianBilinear_isPosSemidef hconvex hf x)

/-- The Euclidean operator induced by the Hessian matrix of a twice continuously differentiable
function is the Riesz representation of its second derivative. -/
lemma hessianMatrix_toEuclideanCLM_eq_continuousLinearMapOfHessian
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessian_matrix f x) =
      InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) := by
  have hsymm : (bilinearIteratedFDerivTwo ℝ f x).IsSymm := by
    refine ⟨fun v w ↦ ?_⟩
    simpa [bilinearIteratedFDerivTwo] using
      (hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))).eq v w
  apply ContinuousLinearMap.ext
  intro v
  refine
    (InnerProductSpace.unique_continuousLinearMapOfBilin
      (B := fderiv ℝ (fderiv ℝ f) x)
      (v := v)
      (f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessian_matrix f x) v)
      (fun w ↦ ?_))
  calc
    inner ℝ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessian_matrix f x) v) w
        = inner ℝ w (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessian_matrix f x) v) := by
            rw [real_inner_comm]
    _ = bilinearIteratedFDerivTwo ℝ f x w v := by
          rw [Matrix.inner_toEuclideanCLM]
          simpa [hessian_matrix] using!
            (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec
              ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (bilinearIteratedFDerivTwo ℝ f x)
              w v).symm
    _ = bilinearIteratedFDerivTwo ℝ f x v w := by
          simpa using hsymm.eq w v
    _ = fderiv ℝ (fderiv ℝ f) x v w := by
          simp [bilinearIteratedFDerivTwo]

/-- The norm of the second Fréchet derivative of a twice continuously differentiable function
on real Euclidean space equals the L2 operator norm of its Hessian matrix, in every dimension. -/
lemma hessianOperatorNNNorm_eq_hessianMatrixNNNorm
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    ‖fderiv ℝ (fderiv ℝ f) x‖₊ = ‖hessian_matrix f x‖₊ := by
  apply NNReal.coe_injective
  calc
    ‖fderiv ℝ (fderiv ℝ f) x‖
        = ‖InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x)‖ := by
            symm
            simpa [InnerProductSpace.continuousLinearMapOfBilin] using!
              (LinearIsometry.norm_toContinuousLinearMap_comp
                (f := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry)
                (g := fderiv ℝ (fderiv ℝ f) x))
    _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessian_matrix f x)‖ := by
          rw [← hessianMatrix_toEuclideanCLM_eq_continuousLinearMapOfHessian (hf := hf) x]
    _ = ‖hessian_matrix f x‖ := by
          rw [← Matrix.cstar_norm_def]

/-- The Hessian matrix of `φ` on `G`, computed from the second derivative within `G`
in the standard basis of `ℝⁿ`. -/
def hessianMatrixWithin
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix₂
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (bilinearIteratedFDerivWithinTwo ℝ φ G x)

/-- An entry of the within-Hessian matrix is the within second derivative evaluated on the
corresponding standard Euclidean basis vectors. -/
theorem hessianMatrixWithin_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrixWithin φ G x i j = bilinearIteratedFDerivWithinTwo ℝ φ G x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  exact LinearMap.toMatrix₂_apply _ _ _ _ _

/-- A twice continuously differentiable real-valued function on an open convex subset of
Euclidean space is convex exactly when its within-Hessian matrix is positive semidefinite
at every point of the subset. -/
theorem convexOn_iff_hessianMatrixWithin_posSemidef
    {G : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_open : IsOpen G) (hG_convex : Convex ℝ G) (hφ_c2 : ContDiffOn ℝ 2 φ G) :
    ConvexOn ℝ G φ ↔ ∀ x ∈ G, (hessianMatrixWithin φ G x).PosSemidef := by
  rw [convexOn_iff_bilinearIteratedFDerivWithinTwo_isPosSemidef hG_open hG_convex hφ_c2]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦
    LinearMap.isPosSemidef_iff_posSemidef_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
