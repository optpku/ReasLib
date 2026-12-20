/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Calculus.Gradient.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Gradients and Hessians in a matrix-weighted inner product

For the inner product induced by a positive definite real matrix `A`, the
weighted gradient in Euclidean coordinates is obtained by applying `A⁻¹`
to the ordinary gradient of the coordinate pullback. The weighted Hessian
transported to the same coordinates is the Hessian of that pullback followed
by the action of `A⁻¹`.
-/

public section

open scoped Gradient

noncomputable section

namespace Matrix.PosDef

variable {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})

/-- The weighted Riesz functional in Euclidean coordinates pairs with the image of its
representing vector under the metric matrix. -/
private theorem weighted_toDual_comp_coordEquiv (g : WeightedSpace A) :
    (InnerProductSpace.toDual ℝ (WeightedSpace A) g).comp
        (weightedSpaceCoordEquiv A : EuclideanSpace ℝ (Fin n) →L[ℝ] WeightedSpace A) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (A.1.toEuclideanLin ((weightedSpaceCoordEquiv A).symm g)) := by
  apply ContinuousLinearMap.ext
  intro h
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  conv_lhs => rw [← (weightedSpaceCoordEquiv A).apply_symm_apply g]
  exact Matrix.energyInner_eq A.1 A.2.posSemidef ((weightedSpaceCoordEquiv A).symm g) h

/-- The Euclidean gradient of the coordinate pullback is the transported weighted gradient
acted on by the metric matrix. -/
private theorem euclidean_gradient_eq_metric_transport (f : WeightedSpace A → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (f ∘ weightedSpaceCoordEquiv A) x =
      A.1.toEuclideanLin ((weightedSpaceCoordEquiv A).symm (∇ f (weightedSpaceCoordEquiv A x))) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, ContinuousLinearEquiv.comp_right_fderiv, ← toDual_gradient]
  exact weighted_toDual_comp_coordEquiv A (∇ f (weightedSpaceCoordEquiv A x))

/-- The inverse of a positive definite metric matrix cancels its Euclidean action. -/
private theorem inverse_metric_toEuclideanLin_cancel (v : EuclideanSpace ℝ (Fin n)) :
    (A.1⁻¹).toEuclideanLin (A.1.toEuclideanLin v) = v := by
  have hdet : IsUnit A.1.det := isUnit_iff_ne_zero.mpr (ne_of_gt A.2.det_pos)
  change (toLpLin 2 2 A.1⁻¹ ∘ₗ toLpLin 2 2 A.1) v = v
  rw [← toLpLin_mul_same, nonsing_inv_mul _ hdet, toLpLin_one, LinearMap.id_apply]

/-- The derivative of the weighted gradient transported to Euclidean coordinates is the
intrinsic Hessian conjugated by the coordinate equivalence. -/
private theorem transported_weighted_gradient_fderiv (f : WeightedSpace A → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let e := weightedSpaceCoordEquiv A
    fderiv ℝ (e.symm ∘ (gradient f ∘ e)) x =
      ((e.symm : WeightedSpace A →L[ℝ] EuclideanSpace ℝ (Fin n)).comp (hessian f (e x))).comp
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] WeightedSpace A) := by
  dsimp only
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    hessian_def, ContinuousLinearMap.comp_assoc]

/-- For the inner product induced by a positive definite matrix `A`, the intrinsic gradient
in Euclidean coordinates equals `A⁻¹` applied to the Euclidean gradient of the coordinate pullback. -/
theorem gradient_eq_inverse_gradient (f : WeightedSpace A → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let e := weightedSpaceCoordEquiv A
    e.symm (∇ f (e x)) = (A.1⁻¹).toEuclideanLin (∇ (f ∘ e) x) := by
  dsimp only
  rw [euclidean_gradient_eq_metric_transport, inverse_metric_toEuclideanLin_cancel]

/-- For the inner product induced by a positive definite matrix `A`, the intrinsic Hessian
transported to Euclidean coordinates equals the Euclidean Hessian of the coordinate pullback
followed by the action of `A⁻¹`. Both Hessians are total Fréchet derivatives of the gradients. -/
theorem hessian_eq_inverse_comp_hessian
    (f : WeightedSpace A → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let e := weightedSpaceCoordEquiv A
    let K : WeightedSpace A →L[ℝ] WeightedSpace A := hessian f (e x)
    let H₀ : WeightedSpace A →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (e.symm : WeightedSpace A →L[ℝ] EuclideanSpace ℝ (Fin n)).comp K
    let H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      H₀.comp (e : EuclideanSpace ℝ (Fin n) →L[ℝ] WeightedSpace A)
    H = (A.1⁻¹).toEuclideanLin.toContinuousLinearMap.comp (hessian (f ∘ e) x) := by
  let e := weightedSpaceCoordEquiv A
  let H := ((e.symm : WeightedSpace A →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (hessian f (e x))).comp (e : EuclideanSpace ℝ (Fin n) →L[ℝ] WeightedSpace A)
  have hdet : IsUnit A.1.det := isUnit_iff_ne_zero.mpr (ne_of_gt A.2.det_pos)
  let M := (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.1
    hdet).toContinuousLinearEquiv
  have hM (v : EuclideanSpace ℝ (Fin n)) : M v = A.1.toEuclideanLin v := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  have hgrad : gradient (f ∘ e) = M ∘ (e.symm ∘ (gradient f ∘ e)) := by
    funext y
    exact (euclidean_gradient_eq_metric_transport A f y).trans (hM _).symm
  have hmetric : hessian (f ∘ e) x = M.toContinuousLinearMap.comp H := by
    rw [hessian_def, hgrad, ContinuousLinearEquiv.comp_fderiv]
    exact congrArg M.toContinuousLinearMap.comp (transported_weighted_gradient_fderiv A f x)
  change H = (A.1⁻¹).toEuclideanLin.toContinuousLinearMap.comp (hessian (f ∘ e) x)
  apply ContinuousLinearMap.ext
  intro v
  rw [hmetric, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change H v = (A.1⁻¹).toEuclideanLin (M (H v))
  rw [hM, inverse_metric_toEuclideanLin_cancel]

end Matrix.PosDef
