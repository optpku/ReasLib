/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Derivatives of nonlinear least squares

For the objective `x ↦ (1 / 2) * ‖r x‖²` with a Euclidean residual map
`r`, the gradient at a differentiability point is the transposed residual
Jacobian applied to the residual. Equivalently, it is the sum of the
residual coordinates times their gradients. At a `C²` point the Hessian
is the sum of the Jacobian-row outer products and the residual-weighted
coordinate Hessians.
-/

public section

noncomputable section

open Matrix
open scoped LeastSquares

variable {m n : ℕ}

/-- The stored least-squares gradient is the adjoint of the residual's Fréchet
derivative applied to the residual vector. -/
theorem leastSquaresGradient_eq_fderivAdjoint_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    g[r](x) = (fderiv ℝ r x).adjoint (r x) := by
  have hJacobianLin :
      Matrix.toEuclideanLin (J[r](x)) = (fderiv ℝ r x).toLinearMap :=
    LinearMap.ext fun v ↦ residualJacobianMatrix_apply_eq_fderiv r x v
  calc
    g[r](x) = Matrix.toEuclideanLin ((J[r](x))ᵀ) (r x) := by rfl
    _ = ((Matrix.toEuclideanLin (J[r](x))).adjoint) (r x) := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            congrArg (fun L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ L (r x))
              (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := J[r](x)))
    _ = ((fderiv ℝ r x).toLinearMap.adjoint) (r x) := by rw [hJacobianLin]
    _ = ((fderiv ℝ r x).adjoint.toLinearMap) (r x) := by
          rw [ContinuousLinearMap.adjoint_toLinearMap]
    _ = (fderiv ℝ r x).adjoint (r x) := rfl

/-- The least-squares gradient is continuous at any point where the residual is `C¹`. -/
theorem ContDiffAt.continuousAt_leastSquaresGradient
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ 1 r x) :
    ContinuousAt (leastSquaresGradient r) x := by
  have hFDeriv := hr.continuousAt_fderiv (by norm_num)
  have hAdjoint :
      ContinuousAt (fun y ↦ (fderiv ℝ r y).adjoint) x :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp hFDeriv
  simpa only [show leastSquaresGradient r = fun y ↦ (fderiv ℝ r y).adjoint (r y) from
    funext (leastSquaresGradient_eq_fderivAdjoint_apply r)] using
      hAdjoint.clm_apply hr.continuousAt

/-- Pairing `J(x)ᵀ w` with a test vector agrees with
pairing `w` against the residual derivative in that direction. -/
private lemma inner_transposeJacobian_apply_vec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (((residualJacobianMatrix r x)ᵀ).toEuclideanLin w) y =
      inner ℝ w ((fderiv ℝ r x) y) := by
  rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, residualJacobianMatrix,
    Matrix.toLin_toMatrix]
  rfl

/-- At a differentiability point of the residual, the gradient of its half-squared norm
is the Euclidean vector `J(x)ᵀ r(x)`. -/
theorem gradient_nonlinearLeastSquaresObjective
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hr : DifferentiableAt ℝ r x) :
    gradient (nonlinearLeastSquaresObjective r) x = g[r](x) := by
  have hResidualDeriv : HasFDerivAt r (fderiv ℝ r x) x := hr.hasFDerivAt
  have hNormSq :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖r y‖ ^ (2 : ℕ))
        (2 • (innerSL ℝ) (r x) ∘SL fderiv ℝ r x) x := by
    simpa using hResidualDeriv.norm_sq
  have hObjectiveRaw :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ) / 2) * ‖r y‖ ^ (2 : ℕ))
        (((1 / 2 : ℝ) : ℝ) • (2 • (innerSL ℝ) (r x) ∘SL fderiv ℝ r x)) x := by
    simpa using hNormSq.const_mul ((1 / 2 : ℝ))
  have hObjectiveEq :
      nonlinearLeastSquaresObjective r =
        fun y : EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ) / 2) * ‖r y‖ ^ (2 : ℕ) := by
    ext y
    rw [nonlinearLeastSquaresObjective_eq_half_norm_sq]
  have hObjective :
      HasFDerivAt (nonlinearLeastSquaresObjective r)
        (((1 / 2 : ℝ) : ℝ) • (2 • (innerSL ℝ) (r x) ∘SL fderiv ℝ r x)) x := by
    simpa [hObjectiveEq] using hObjectiveRaw
  have hDual :
      (((1 / 2 : ℝ) : ℝ) • (2 • (innerSL ℝ) (r x) ∘SL fderiv ℝ r x)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (g[r](x)) := by
    ext y
    -- The derivative is the Riesz dual of `J(x)ᵀ r(x)`.
    simpa [leastSquaresGradient, _root_.smul_apply] using
      (inner_transposeJacobian_apply_vec r x (r x) y).symm
  have hGradientAt : HasGradientAt (nonlinearLeastSquaresObjective r) g[r](x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    rw [← hDual]
    exact hObjective
  exact hGradientAt.gradient

/-- The gradient of a residual coordinate is the
corresponding row of `J(x)` transported back through `J(x)ᵀ`. -/
private theorem residualCoordinateGradient_eq_transposeJacobianBasis
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (hr : DifferentiableAt ℝ r x) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i) x =
      ((J[r](x))ᵀ).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ i) := by
  let coord : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have hcoord :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i)
        (coord.comp (fderiv ℝ r x)) x := by
    -- Differentiate the scalar residual coordinate by composing the residual map with the
    -- continuous coordinate projection.
    have hcoord' : HasFDerivAt (coord ∘ r) (coord.comp (fderiv ℝ r x)) x :=
      coord.hasFDerivAt.comp x hr.hasFDerivAt
    have hfun :
        (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i) = coord ∘ r := by
      funext y
      simp [coord, Function.comp]
    rw [hfun]
    exact hcoord'
  have hdual :
      coord.comp (fderiv ℝ r x) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (((J[r](x))ᵀ).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ i)) := by
    ext y
    -- Compare both linear functionals through the canonical Euclidean basis coordinate `i`.
    calc
      coord ((fderiv ℝ r x) y)
          = EuclideanSpace.equiv (Fin m) ℝ ((fderiv ℝ r x) y) i := by
              simp [coord]
      _ = inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) ((fderiv ℝ r x) y) := by
            symm
            simpa using
              (EuclideanSpace.basisFun_inner (ι := Fin m) (𝕜 := ℝ) ((fderiv ℝ r x) y) i)
      _ = inner ℝ (((J[r](x))ᵀ).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ i)) y := by
            symm
            exact inner_transposeJacobian_apply_vec (r := r) (x := x)
              (w := EuclideanSpace.basisFun (Fin m) ℝ i) (y := y)
  have hgrad :
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i)
        (((J[r](x))ᵀ).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ i)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hcoord.congr_fderiv hdual
  exact hgrad.gradient

/-- At a differentiability point of the residual map, applying the transposed Jacobian to
`w` is the sum of the residual-coordinate gradients weighted by the coordinates of `w`. -/
theorem LeastSquares.transposeJacobian_apply_eq_sum_smul_gradient
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m))
    (hr : DifferentiableAt ℝ r x) :
    ((J[r](x))ᵀ).toEuclideanLin w =
      ∑ i : Fin m,
        EuclideanSpace.equiv (Fin m) ℝ w i •
          gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i) x := by
  let coeff : Fin m → ℝ := EuclideanSpace.equiv (Fin m) ℝ w
  have hExpand :
      w = ∑ i : Fin m,
        coeff i • EuclideanSpace.basisFun (Fin m) ℝ i := by
    simpa [coeff] using ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w).symm
  calc
    ((J[r](x))ᵀ).toEuclideanLin w = ((J[r](x))ᵀ).toEuclideanLin
        (∑ i : Fin m, coeff i • EuclideanSpace.basisFun (Fin m) ℝ i) :=
      congrArg (((J[r](x))ᵀ).toEuclideanLin) hExpand
    _ = ∑ i : Fin m,
          coeff i •
            ((J[r](x))ᵀ).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ i) := by
            simp
    _ = ∑ i : Fin m,
          coeff i •
            gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i) x := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [residualCoordinateGradient_eq_transposeJacobianBasis (r := r) (x := x)
              (i := i) hr]

/-- At a differentiability point of the residual, the least-squares gradient field
is the sum of the coordinate gradients weighted by their residual values. -/
theorem leastSquaresGradient_eq_sum
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hr : DifferentiableAt ℝ r x) :
    g[r](x) =
      ∑ i : Fin m,
        EuclideanSpace.equiv (Fin m) ℝ (r x) i •
          gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i) x := by
  simpa only [leastSquaresGradient] using
    LeastSquares.transposeJacobian_apply_eq_sum_smul_gradient r x (r x) hr

/-- The Hessian matrix attached to one residual coordinate
is exactly the derivative of that coordinate's gradient, expressed in the Euclidean matrix model. -/
private theorem residualCoordinateGradient_hasFDerivAt_hessianMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (hResidualC2 : ContDiffAt ℝ 2 r x) :
    HasFDerivAt (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i))
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (residualCoordinateHessianMatrix r i x))) x := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i
  let coord : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have hphiEq : φ = coord ∘ r := by
    funext y
    simp [φ, coord, Function.comp]
  have hcoordC2 : ContDiffAt ℝ 2 φ x := by
    -- The residual coordinate inherits the ambient `C²` regularity by composing with a projection.
    rw [hphiEq]
    simpa using coord.contDiff.contDiffAt.comp x hResidualC2
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
  have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x := by
    exact (hcoordC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.hasFDerivAt
  have hgrad := by
    -- Transport the second derivative through the Riesz isomorphism defining `gradient`.
    simpa [φ, gradient, Function.comp, e] using ((e.hasFDerivAt).comp x hfd)
  have hclmEq :
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (residualCoordinateHessianMatrix r i x)) =
        fderiv ℝ (gradient φ) x := by
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (ConvexAnalysis.hessian φ x) = _
    exact ConvexAnalysis.toEuclideanCLM_hessian φ x
  have htarget :
      (e.toContinuousLinearMap ∘SL fderiv ℝ (fderiv ℝ φ) x) =
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (residualCoordinateHessianMatrix r i x)) := by
    exact (show fderiv ℝ (gradient φ) x = _ from
      (show HasFDerivAt (gradient φ) _ x from hgrad).fderiv).symm.trans hclmEq.symm
  -- Replace the canonical derivative spelling by the residual-coordinate Hessian matrix.
  simpa [φ] using (show HasFDerivAt (gradient φ) _ x from hgrad).congr_fderiv htarget

/-- Differentiating one residual-weighted coordinate-gradient
summand produces the textbook rank-one `Jᵢ(x)ᵀ Jᵢ(x)` term plus the weighted Hessian correction. -/
private theorem residualCoordinateWeightedGradient_hasFDerivAt
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (hResidualC2 : ContDiffAt ℝ 2 r x) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        EuclideanSpace.equiv (Fin m) ℝ (r y) i •
        gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r z) i) y)
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
          EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x))) x := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i
  have hrDiff : DifferentiableAt ℝ r x :=
    hResidualC2.differentiableAt (by norm_num)
  have hphiDiff : DifferentiableAt ℝ φ x := by
    -- The scalar residual coordinate is differentiable because it is a projection of `r`.
    let coord : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    have hphiEq : φ = coord ∘ r := by
      funext y
      simp [φ, coord, Function.comp]
    rw [hphiEq]
    exact (coord.hasFDerivAt.comp x hrDiff.hasFDerivAt).differentiableAt
  have hphiDeriv :
      HasFDerivAt φ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient φ x)) x :=
    hphiDiff.hasGradientAt.hasFDerivAt
  have hgradDeriv :
      HasFDerivAt (gradient φ)
        (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (residualCoordinateHessianMatrix r i x))) x :=
    residualCoordinateGradient_hasFDerivAt_hessianMatrix (r := r) (x := x) (i := i) hResidualC2
  have hprod :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y • gradient φ y)
        (φ x •
            ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
              (residualCoordinateHessianMatrix r i x)) +
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient φ x)).smulRight (gradient φ x))) x :=
    hphiDeriv.smul hgradDeriv
  have hgradCoords :
      (gradient φ x).ofLp = fun j : Fin n ↦ J[r](x) i j := by
    -- Read the gradient coordinates from the `i`-th Jacobian row.
    ext j
    have hgradEq :=
      residualCoordinateGradient_eq_transposeJacobianBasis (r := r) (x := x) (i := i) hrDiff
    have hcoordEq := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp j) hgradEq
    simpa [φ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, residualJacobianMatrix,
      EuclideanSpace.basisFun_apply, dotProduct] using hcoordEq
  let gradφx : EuclideanSpace ℝ (Fin n) := gradient φ x
  have hRankOneSymm :
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) gradφx).smulRight gradφx)) =
        Matrix.vecMulVec gradφx gradφx := by
    -- Express the scalar-derivative term as the Euclidean matrix of the rank-one map.
    change Matrix.toEuclideanLin.symm ((((innerSL ℝ gradφx).smulRight gradφx).toLinearMap)) = _
    simpa [gradφx, InnerProductSpace.rankOne_def] using
      (InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := ℝ) (x := gradφx) (y := gradφx))
  have hRankOne :
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) gradφx).smulRight gradφx) =
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j))) := by
    have hRankOneMatrix :
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) gradφx).smulRight gradφx)) =
          Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) := by
      simpa [gradφx, hgradCoords] using hRankOneSymm
    simpa using congrArg
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) hRankOneMatrix
  have hTargetDeriv :
      (φ x •
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
            (residualCoordinateHessianMatrix r i x)) +
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) gradφx).smulRight gradφx)) =
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
            EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x)) := by
    -- Keep the derivative on the CLM side and combine the rank-one and Hessian pieces once.
    rw [hRankOne, map_add, map_smul]
    simp [φ, add_comm]
  simpa [φ] using hprod.congr_fderiv hTargetDeriv

/-- The least-squares Hessian matrix is the sum of the Jacobian-row outer products
and the residual-weighted coordinate Hessians. -/
private theorem leastSquaresHessianMatrix_eq_sum_aux
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    G[r](x) =
      ∑ i : Fin m,
        (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
          EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x) := by
  symm
  rw [leastSquaresHessianMatrix, leastSquaresCorrectionMatrix]
  ext a b
  rw [Finset.sum_add_distrib]
  simp [Matrix.mul_apply, Matrix.vecMulVec]
  rw [Matrix.sum_apply]
  simp

/-- If the residual is `C²` at `x`, the derivative of its least-squares gradient field
is the Euclidean action of `J(x)ᵀ J(x) + ∑ i, r_i(x) • ∇² r_i(x)`. -/
theorem hasFDerivAt_leastSquaresGradient
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiffAt ℝ 2 r x) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g[r](y))
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (G[r](x)))) x := by
  let sumField : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    ∑ i : Fin m,
      EuclideanSpace.equiv (Fin m) ℝ (r y) i •
        gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r z) i) y
  -- Differentiate the finite residual-coordinate sum one summand at a time.
  have hsum :
      HasFDerivAt
        sumField
        (∑ i : Fin m,
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
            (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
              EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x))) x := by
    simpa [sumField] using
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        residualCoordinateWeightedGradient_hasFDerivAt (r := r) (x := x) (i := i) hResidualC2)
  have hMatrixSum :
      (∑ i : Fin m,
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
            EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x))) =
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (G[r](x))) := by
    simpa using congrArg
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
      (leastSquaresHessianMatrix_eq_sum_aux r x).symm
  have hsumEventually : (fun y : EuclideanSpace ℝ (Fin n) ↦ g[r](y)) =ᶠ[nhds x] sumField := by
    have hResidualEventually : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 r y :=
      hResidualC2.eventually (by norm_num)
    filter_upwards [hResidualEventually] with y hy
    exact leastSquaresGradient_eq_sum r y (hy.differentiableAt (by norm_num))
  exact (hsum.congr_fderiv hMatrixSum).congr_of_eventuallyEq hsumEventually

/-- If the residual is `C²` at `x`, the Hessian of its half-squared norm is
`J(x)ᵀ J(x) + S(x)`, where `S(x)` sums the residual-weighted coordinate Hessians. -/
theorem hessian_nonlinearLeastSquaresObjective
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hResidualC2 : ContDiffAt ℝ 2 r x) :
    ConvexAnalysis.hessian (nonlinearLeastSquaresObjective r) x = G[r](x) := by
  have hGradientEventually :
      gradient (nonlinearLeastSquaresObjective r) =ᶠ[nhds x]
        (fun y : EuclideanSpace ℝ (Fin n) ↦ g[r](y)) := by
    have hResidualEventually : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 r y :=
      hResidualC2.eventually (by norm_num)
    filter_upwards [hResidualEventually] with y hy
    exact gradient_nonlinearLeastSquaresObjective r y (hy.differentiableAt (by norm_num))
  exact ConvexAnalysis.hessian_eq_of_hasFDerivAt_gradient (nonlinearLeastSquaresObjective r) x
    (G[r](x)) ((hasFDerivAt_leastSquaresGradient r x hResidualC2).congr_of_eventuallyEq
      hGradientEventually)

/-- At a `C²` point of the residual, the least-squares Hessian matrix is the sum of
each Jacobian row's outer product with itself and each coordinate Hessian weighted by
its residual value. -/
theorem leastSquaresHessianMatrix_eq_sum
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (_hResidualC2 : ContDiffAt ℝ 2 r x) :
    G[r](x) =
      ∑ i : Fin m,
        (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
          EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x) :=
  leastSquaresHessianMatrix_eq_sum_aux r x
