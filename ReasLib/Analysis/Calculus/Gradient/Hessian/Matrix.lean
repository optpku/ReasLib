/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.QuadraticScaling
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr
public import ReasLib.Analysis.Calculus.Gradient.Hessian
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import ReasLib.Analysis.Calculus.Gradient.Hessian.Optimality
import ReasLib.LinearAlgebra.Matrix.PosDef.Operator
import ReasLib.Analysis.Matrix.PosDef

/-!
# Hessian matrices in Euclidean space

`ConvexAnalysis.hessian` represents the derivative of the gradient in the
standard orthonormal basis. The module gives entry formulas for the Hessian
and for its derivative in a prescribed direction, and relates the Hessian
matrix to the operator-valued Hessian.

Positive definiteness at a stationary point gives a strict local minimum
under differentiability of the gradient. At a local minimum of a `C²`
function the gradient vanishes and the Hessian matrix is positive
semidefinite. Lipschitz continuity of the Hessian gives two-sided Loewner
bounds for the matrices. A local version packages a matrix representation of
the derivative and an operator-norm Lipschitz bound on a common ball.
-/

@[expose] public section

namespace ConvexAnalysis

/-- The Hessian matrix of a real function on Euclidean space, obtained from the Fréchet
derivative of its gradient through the Euclidean matrix equivalence. -/
noncomputable def hessian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM :
      Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (gradient f) x)

/-- Transporting the Hessian matrix back to a continuous linear map gives the derivative of
the gradient. -/
theorem toEuclideanCLM_hessian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (hessian f x) = fderiv ℝ (gradient f) x := by
  -- Unfold the Hessian once, reducing the claim to the equivalence round-trip law.
  simpa only [hessian] using
    (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM :
      Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (fderiv ℝ (gradient f) x))

/-- If the Euclidean action of `A` is the Fréchet derivative of the gradient of `f`
at `x`, then `A` is the Hessian matrix of `f` at `x`. -/
theorem hessian_eq_of_hasFDerivAt_gradient {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : HasFDerivAt (gradient f) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x) :
    hessian f x = A :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
    ((toEuclideanCLM_hessian f x).trans hA.fderiv)

/-- If the Hessian matrix of `f` at `x` minus `μ` times the identity is positive semidefinite,
then the Hessian operator at `x` minus the same scalar multiple of the identity is positive. -/
theorem isPositive_hessian_sub_smul_one_of_posSemidef
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : (hessian f x - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (_root_.hessian f x -
      μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive := by
  have hpos := Matrix.isPositive_toEuclideanCLM_iff.mpr h
  rw [map_sub, map_smul, map_one, toEuclideanCLM_hessian] at hpos
  simpa only [hessian_def] using hpos

/-- The standard orthonormal basis matrix of the Fréchet derivative of the Hessian of `f`
at `x` evaluated in direction `u`. -/
noncomputable abbrev hessianDerivMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ)
    (fderiv ℝ (_root_.hessian f) x u).toLinearMap

@[inherit_doc _root_.ConvexAnalysis.hessianDerivMatrix]
scoped[Gradient] notation "∇³" => _root_.ConvexAnalysis.hessianDerivMatrix

/-- Entry `(i,j)` pairs the `i`th standard basis vector with the directional derivative
of the Hessian applied to the `j`th standard basis vector. -/
theorem hessianDerivMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianDerivMatrix f x u i j =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (fderiv ℝ (_root_.hessian f) x u (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  exact LinearMap.toMatrixOrthonormal_apply_apply (EuclideanSpace.basisFun (Fin n) ℝ)
    (fderiv ℝ (_root_.hessian f) x u).toLinearMap i j

/-- The Euclidean linear map of the direction-dependent Hessian matrix recovers the
linear action of the Fréchet derivative of the Hessian at `x` in direction `u`. -/
theorem hessianDerivMatrix_toEuclideanLin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    (hessianDerivMatrix f x u).toEuclideanLin = (fderiv ℝ (_root_.hessian f) x u).toLinearMap := by
  rw [hessianDerivMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (_root_.hessian f) x u).toLinearMap

end ConvexAnalysis

namespace BFGS.Scale

/-- The derivative of the scaled objective's gradient corresponds to the original
Hessian linear map at the inverse-scaled point. -/
theorem hessian_objective {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 2 F)
    (z : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (gradient (objective c F)) z) =
      (Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (gradient F) (c⁻¹ • z)) := by
  rw [fderiv_gradient_objective hc hF z]

end BFGS.Scale

open scoped Gradient MatrixOrder

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Entry `(i,j)` pairs standard basis vector `i` with the Hessian applied to basis vector `j`. -/
theorem hessianMatrix_apply (i j : Fin n) :
    ConvexAnalysis.hessian f x i j =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (hessian f x (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  rw [hessian_def]
  exact LinearMap.toMatrixOrthonormal_apply_apply (EuclideanSpace.basisFun (Fin n) ℝ)
    (fderiv ℝ (gradient f) x) i j

/-- If a real-valued function on Euclidean space is twice continuously differentiable at `x`,
its Hessian matrix in the standard orthonormal basis is symmetric at `x`. -/
theorem ConvexAnalysis.hessian_isSymm {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (ConvexAnalysis.hessian f x).IsSymm := by
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hessian_isSelfAdjoint hf)
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ConvexAnalysis.hessian f x j i = inner ℝ (_root_.hessian f x (e i)) (e j) := by
      rw [hessianMatrix_apply, real_inner_comm]
    _ = inner ℝ (e i) (_root_.hessian f x (e j)) := hsymm (e i) (e j)
    _ = ConvexAnalysis.hessian f x i j := (hessianMatrix_apply f x i j).symm

/-- The inner product with standard basis vector `i` gives coordinate `i` of the gradient. -/
private lemma gradient_coordinate_eq_inner_basis (i : Fin n) :
    (fun y ↦ gradient f y i) = fun y ↦ inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (gradient f y) := by
  funext y
  exact (EuclideanSpace.basisFun_inner (ι := Fin n) (𝕜 := ℝ) (x := gradient f y) (i := i)).symm

/-- If the gradient is differentiable at `x`, its coordinate derivative is the coordinate
functional composed with the Hessian operator. -/
lemma hasFDerivAt_gradient_coordinate (i : Fin n) (hgrad : DifferentiableAt ℝ (∇ f) x) :
    HasFDerivAt (fun y ↦ gradient f y i)
      (((innerSL ℝ) (EuclideanSpace.basisFun (Fin n) ℝ i)).comp (hessian f x)) x := by
  rw [gradient_coordinate_eq_inner_basis f i, hessian_def]
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (((innerSL ℝ) (EuclideanSpace.basisFun (Fin n) ℝ i)).hasFDerivAt.comp x hgrad.hasFDerivAt)

/-- Differentiating gradient coordinate `i` along standard basis vector `j` gives coordinate
`i` of the Hessian applied to that vector when the gradient is differentiable at `x`. -/
private lemma fderiv_gradient_coordinate_apply_basis (i j : Fin n)
    (hgrad : DifferentiableAt ℝ (∇ f) x) :
    fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.basisFun (Fin n) ℝ j) =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (hessian f x (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  rw [(hasFDerivAt_gradient_coordinate f x i hgrad).fderiv]
  rfl

/-- If the gradient is differentiable at `x`, entry `(i,j)` of the Hessian is the second
partial derivative obtained by differentiating gradient coordinate `i` in basis direction `j`. -/
theorem hessianMatrix_apply_eq_fderiv_gradient_coordinate (i j : Fin n)
    (hgrad : DifferentiableAt ℝ (∇ f) x) :
    ConvexAnalysis.hessian f x i j =
      fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  rw [hessianMatrix_apply, fderiv_gradient_coordinate_apply_basis f x i j hgrad]

/-- The Euclidean linear map of the Hessian matrix recovers the intrinsic Hessian operator. -/
theorem hessianMatrix_toEuclideanLin :
    (ConvexAnalysis.hessian f x).toEuclideanLin = (hessian f x).toLinearMap := by
  simpa only [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, hessian_def] using
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L.toLinearMap)
      (ConvexAnalysis.toEuclideanCLM_hessian f x)

section

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}

/-- The Euclidean Hessian matrix and the intrinsic Hessian operator
have the same quadratic form. -/
private lemma matrix_quadratic_form_rewrite
    (h : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (((ConvexAnalysis.hessian f xStar).toEuclideanLin) h) h = inner ℝ (_root_.hessian f xStar h) h := by
  -- Rewrite the matrix-side action through the canonical Euclidean Hessian operator.
  have hlin :
      ((ConvexAnalysis.hessian f xStar).toEuclideanLin) h = _root_.hessian f xStar h := by
    simpa using DFunLike.congr_fun (hessianMatrix_toEuclideanLin f xStar) h
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ inner ℝ v h) hlin

/-- A positive-definite Hessian matrix gives a uniform positive quadratic lower bound
for the intrinsic Hessian operator. -/
private lemma hessian_posDef_quadratic_lower_bound
    (hH : (ConvexAnalysis.hessian f xStar).PosDef) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ h : EuclideanSpace ℝ (Fin n), μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (_root_.hessian f xStar h) h := by
  obtain ⟨μ, hμ, _M, _hM, hbounds⟩ :=
    posDef_exists_quadraticForm_bounds (ConvexAnalysis.hessian f xStar) hH
  refine ⟨μ, hμ, ?_⟩
  intro h
  -- Keep only the lower matrix-side coercivity bound and rewrite it intrinsically.
  calc
    μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (((ConvexAnalysis.hessian f xStar).toEuclideanLin) h) h := by
      simpa using (hbounds h).1
    _ = inner ℝ (_root_.hessian f xStar h) h := by
      simpa using matrix_quadratic_form_rewrite (f := f) (xStar := xStar) h

/-- If `f : ℝⁿ → ℝ` is stationary at `xStar`, the gradient map `∇ f` is
differentiable at `xStar`, and the Hessian matrix `hessian f xStar` is positive definite, then
`xStar` is a strict local minimizer of `f`. -/
theorem ConvexAnalysis.strict_local_minimizer_of_hessian_posDef
    (hstationary : HasGradientAt f 0 xStar)
    (hgradDiff : DifferentiableAt ℝ (∇ f) xStar)
    (hH : (ConvexAnalysis.hessian f xStar).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : EuclideanSpace ℝ (Fin n), y ≠ xStar → dist y xStar < δ → f xStar < f y := by
  obtain ⟨μ, hμ, hμbound⟩ := hessian_posDef_quadratic_lower_bound (f := f) (xStar := xStar) hH
  exact strict_local_minimizer_of_gradient_zero_of_hessian_lower_bound
    hstationary hgradDiff hμ hμbound

end

/-- If a real-valued function on Euclidean space is twice continuously differentiable at a
local minimizer `xStar`, then its gradient vanishes and its Hessian matrix in the standard
orthonormal basis is positive semidefinite at `xStar`. -/
theorem ConvexAnalysis.gradient_eq_zero_and_hessian_posSemidef_of_isLocalMin
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f xStar) (hmin : IsLocalMin f xStar) :
    ∇ f xStar = 0 ∧ (ConvexAnalysis.hessian f xStar).PosSemidef := by
  obtain ⟨hgrad, hH⟩ := _root_.isLocalMin_gradient_eq_zero_and_hessian_isPositive hf hmin
  refine ⟨hgrad, Matrix.isPositive_toEuclideanLin_iff.mp ?_⟩
  rw [hessianMatrix_toEuclideanLin]
  exact hH.toLinearMap

/-- If a real-valued function on Euclidean space has `M`-Lipschitz Hessian, its Hessian
matrices at `x` and `y` differ by at most `M ‖y - x‖ I` in Loewner order. -/
theorem HasLipschitzContinuousHessian.matrix_loewner_bounds
    {M : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian M))
    (x y : EuclideanSpace ℝ (Fin n)) :
    let s : ℝ := (M : ℝ) * ‖y - x‖
    ConvexAnalysis.hessian f x - s • 1 ≤ ConvexAnalysis.hessian f y ∧
      ConvexAnalysis.hessian f y ≤ ConvexAnalysis.hessian f x + s • 1 := by
  let s : ℝ := (M : ℝ) * ‖y - x‖
  have hcore := HasLipschitzContinuousHessian.loewner_bounds hf x y
  dsimp [s] at hcore ⊢
  rcases hcore with ⟨hlower, hupper⟩
  have hlower_pos :
      (hessian f y - (hessian f x - s •
        (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))).IsPositive := by
    simpa only [s, ContinuousLinearMap.le_def] using hlower
  have hupper_pos :
      ((hessian f x + s •
        (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) - hessian f y).IsPositive := by
    simpa [ContinuousLinearMap.le_def] using hupper
  constructor
  · refine sub_nonneg.mp ?_
    rw [Matrix.nonneg_iff_posSemidef, ← Matrix.isPositive_toEuclideanLin_iff]
    change
      (((ConvexAnalysis.hessian f y - (ConvexAnalysis.hessian f x - s • 1)).toEuclideanLin :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive
    have hbridge :
        ((ConvexAnalysis.hessian f y - (ConvexAnalysis.hessian f x - s • 1)).toEuclideanLin :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          ((hessian f y - (hessian f x - s •
            (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      calc
        ((ConvexAnalysis.hessian f y - (ConvexAnalysis.hessian f x - s • 1)).toEuclideanLin :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
            = ((ConvexAnalysis.hessian f y).toEuclideanLin :
                EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
                (((ConvexAnalysis.hessian f x).toEuclideanLin :
                  EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
                    s • LinearMap.id) := by
                    simp
        _ = (hessian f y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
              ((hessian f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
                s • LinearMap.id) := by
                rw [hessianMatrix_toEuclideanLin, hessianMatrix_toEuclideanLin]
        _ = ((hessian f y - (hessian f x - s •
            (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
              ext z
              simp
    rw [hbridge]
    exact hlower_pos.toLinearMap
  · refine sub_nonneg.mp ?_
    rw [Matrix.nonneg_iff_posSemidef, ← Matrix.isPositive_toEuclideanLin_iff]
    change
      (((ConvexAnalysis.hessian f x + s • 1 - ConvexAnalysis.hessian f y).toEuclideanLin :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive
    have hbridge :
        ((ConvexAnalysis.hessian f x + s • 1 - ConvexAnalysis.hessian f y).toEuclideanLin :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          (((hessian f x + s •
            (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) - hessian f y) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      calc
        ((ConvexAnalysis.hessian f x + s • 1 - ConvexAnalysis.hessian f y).toEuclideanLin :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
            = ((ConvexAnalysis.hessian f x).toEuclideanLin :
                EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
                s • LinearMap.id - ((ConvexAnalysis.hessian f y).toEuclideanLin :
                  EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
                    simp
        _ = (hessian f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) + s • LinearMap.id -
              (hessian f y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
                rw [hessianMatrix_toEuclideanLin, hessianMatrix_toEuclideanLin]
        _ = (((hessian f x + s •
            (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) - hessian f y) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
              ext z
              simp
    rw [hbridge]
    exact hupper_pos.toLinearMap

section

open scoped Matrix.Norms.L2Operator

/-- A matrix field `G` is a local Lipschitz Hessian matrix field for `f` at `xStar` when
on some ball about `xStar`, `G x` represents the Hessian of `f` and varies Lipschitzly in
operator norm. -/
def HasLocalLipschitzHessianMatrixAt
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0,
    (∀ x, x ∈ Metric.ball xStar ε →
      HasFDerivAt (gradient f)
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G x))
        x) ∧
      ∃ L, 0 ≤ L ∧ ∀ x y,
        x ∈ Metric.ball xStar ε →
        y ∈ Metric.ball xStar ε →
        ‖G x - G y‖ ≤ L * ‖x - y‖

/-- The local Hessian condition is equivalent to derivative representation and an
operator-norm Lipschitz bound on a common open ball of positive radius. -/
theorem hasLocalLipschitzHessianMatrixAt_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasLocalLipschitzHessianMatrixAt f G xStar ↔
      ∃ ε > 0,
        (∀ x, x ∈ Metric.ball xStar ε →
          HasFDerivAt (gradient f)
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G x))
            x) ∧
          ∃ L, 0 ≤ L ∧ ∀ x y,
            x ∈ Metric.ball xStar ε →
            y ∈ Metric.ball xStar ε →
            ‖G x - G y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- A field representing the Fréchet derivative of the gradient everywhere satisfies the
local Hessian condition wherever it has an operator-norm Lipschitz bound on a ball. -/
theorem hasLocalLipschitzHessianMatrixAt_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hHessian : ∀ x,
      HasFDerivAt (gradient f)
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G x))
        x)
    (hLipschitz : ∃ ε > 0, ∃ L, 0 ≤ L ∧ ∀ x y,
      x ∈ Metric.ball xStar ε →
      y ∈ Metric.ball xStar ε →
      ‖G x - G y‖ ≤ L * ‖x - y‖) :
    HasLocalLipschitzHessianMatrixAt f G xStar := by
  rcases hLipschitz with ⟨ε, hε, L, hL_nonneg, hL⟩
  refine ⟨ε, hε, ?_, L, hL_nonneg, hL⟩
  intro x _
  exact hHessian x

/-- A locally Lipschitz Hessian matrix field yields a ball on which the gradient is
differentiable and its Fréchet derivative is represented by the field and is Lipschitz. -/
theorem HasLocalLipschitzHessianMatrixAt.exists_ball_fderiv
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hHessian : HasLocalLipschitzHessianMatrixAt f G xStar) :
    ∃ ε > 0, ∃ γ : NNReal,
      DifferentiableOn ℝ (gradient f) (Metric.ball xStar ε) ∧
      (∀ x, x ∈ Metric.ball xStar ε →
        fderiv ℝ (gradient f) x =
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G x))) ∧
      LipschitzOnWith γ (fun x ↦ fderiv ℝ (gradient f) x) (Metric.ball xStar ε) := by
  rcases hHessian with ⟨ε, hε, hDeriv, L, _hL_nonneg, hL⟩
  refine ⟨ε, hε, Real.toNNReal L, ?_, ?_, ?_⟩
  · -- Each pointwise Hessian witness gives differentiability of `gradient f` on the ball.
    intro x hx
    exact (hDeriv x hx).differentiableAt.differentiableWithinAt
  · -- Keep the derivative spelling synchronized with the source Hessian matrix field.
    intro x hx
    exact (hDeriv x hx).fderiv
  · -- Transport the matrix norm to the norm of the Fréchet derivative.
    refine LipschitzOnWith.of_dist_le' ?_
    intro x hx y hy
    calc
      dist (fderiv ℝ (gradient f) x) (fderiv ℝ (gradient f) y)
          = ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ := by
              simp [dist_eq_norm]
      _ = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G x)) -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G y))‖ := by
            rw [(hDeriv x hx).fderiv, (hDeriv y hy).fderiv]
      _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G x - G y)‖ := by
            simp [map_sub]
      _ = ‖G x - G y‖ := by
            simpa using Matrix.l2_opNorm_toEuclideanCLM (G x - G y)
      _ ≤ L * ‖x - y‖ := hL x y hx hy
      _ = L * dist x y := by
            simp [dist_eq_norm]

end
