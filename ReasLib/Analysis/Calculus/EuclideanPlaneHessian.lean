/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Analysis.Convex.HessianPerturbation.Bounds
import ReasLib.LinearAlgebra.Matrix.PosDef.Operator
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Hessians on the Euclidean plane

For real-valued functions on the Euclidean plane, this module represents the
Hessian both as the derivative of the gradient and as a matrix in the
canonical orthonormal basis. Pairing the operator with two directions recovers
the second Fréchet derivative. At a `C²` point, the operator is self-adjoint
and its matrix is symmetric.

The determinant is independent of the representation, and Loewner bounds on
the matrix are equivalent to quadratic-form bounds on the operator. The
Hessian transforms by conjugation under an orthogonal change of coordinates.
For half the squared distance plus a perturbation with Hessian norm at most
`η`, the Hessian matrix lies between `(1 - η) I` and `(1 + η) I`.
-/

public section

noncomputable section

namespace EuclideanPlane

open scoped Matrix

/-- The Hessian of a real-valued function on the Euclidean plane, represented as the
Fréchet derivative of its gradient. -/
def hessian (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (gradient f) x

/-- The operator-valued Hessian unfolds to the Fréchet derivative of the gradient. -/
theorem hessian_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hessian f x = fderiv ℝ (gradient f) x := by
  -- Unfolding the Hessian exposes the same Fréchet derivative on both sides.
  rfl

/-- Pairing the operator-valued Hessian with a direction recovers the second iterated
Fréchet derivative. -/
theorem hessian_apply_inner (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (hessian f x u) v = iteratedFDeriv ℝ 2 f x ![u, v] := by
  simpa only [EuclideanPlane.hessian, _root_.hessian_def] using
    _root_.hessian_apply_inner f x u v

/-- At a point where `f` is `C²`, its operator-valued Hessian is self-adjoint. -/
theorem hessian_isSelfAdjoint (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (hf : ContDiffAt ℝ 2 f x) :
    IsSelfAdjoint (hessian f x) := by
  simpa only [EuclideanPlane.hessian, _root_.hessian_def] using
    _root_.hessian_isSelfAdjoint hf

/-- The matrix of the Hessian in the canonical orthonormal coordinates on the Euclidean plane. -/
def hessianMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.toEuclideanCLM :
    Matrix (Fin 2) (Fin 2) ℝ ≃⋆ₐ[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).symm (hessian f x)

/-- Converting the Hessian matrix back to a Euclidean continuous linear map recovers the Hessian. -/
theorem toEuclideanCLM_hessianMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanCLM :
      Matrix (Fin 2) (Fin 2) ℝ ≃⋆ₐ[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hessianMatrix f x) = hessian f x := by
  -- The matrix was defined by applying the inverse equivalence to the Hessian.
  unfold hessianMatrix
  exact (Matrix.toEuclideanCLM :
    Matrix (Fin 2) (Fin 2) ℝ ≃⋆ₐ[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).apply_symm_apply _

/-- Applying the Hessian agrees in canonical coordinates with multiplying by its Hessian matrix. -/
theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.equiv (Fin 2) ℝ (hessian f x u) =
      hessianMatrix f x *ᵥ EuclideanSpace.equiv (Fin 2) ℝ u := by
  -- Replace the Hessian by its matrix realization and read the result in coordinates.
  rw [← toEuclideanCLM_hessianMatrix f x]
  exact Matrix.ofLp_toEuclideanCLM (hessianMatrix f x) u

/-- At a point where `f` is `C²`, its Hessian matrix is Hermitian, hence symmetric over `ℝ`. -/
theorem hessianMatrix_isHermitian (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsHermitian := by
  -- Transport self-adjointness through the canonical matrix-to-operator equivalence.
  rw [← Matrix.isSymmetric_toEuclideanLin_iff,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rw [toEuclideanCLM_hessianMatrix]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hessian_isSelfAdjoint f x hf)

/-- The determinant of the Hessian matrix equals the determinant of the Hessian linear map. -/
theorem det_hessianMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (hessianMatrix f x).det = LinearMap.det (hessian f x).toLinearMap := by
  -- Compute the determinant after converting both sides to the same coordinate linear map.
  have hop : Matrix.toEuclideanLin (hessianMatrix f x) = (hessian f x).toLinearMap := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_hessianMatrix]
  calc
    (hessianMatrix f x).det =
        LinearMap.det (Matrix.toEuclideanLin (hessianMatrix f x)) :=
      (LinearMap.det_toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (hessianMatrix f x)).symm
    _ = LinearMap.det (hessian f x).toLinearMap := congrArg LinearMap.det hop

/-- A lower Loewner bound on the Hessian matrix is equivalent to the corresponding quadratic-form
bound on the Hessian operator. -/
theorem lowerBound_hessianMatrix_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x - m • 1).PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin 2),
        m * ‖v‖ ^ 2 ≤ inner ℝ (hessian f x v) v := by
  -- Convert the matrix inequality into positivity of the shifted Hessian operator.
  rw [← Matrix.isPositive_toEuclideanCLM_iff]
  simp only [map_sub, map_smul, map_one, toEuclideanCLM_hessianMatrix]
  rw [ContinuousLinearMap.isPositive_iff']
  constructor
  · rintro ⟨_, hquad⟩ v
    -- Expanding the shifted quadratic form gives the stated scalar lower bound.
    have hv := hquad v
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq] at hv
    linarith
  · intro hquad
    refine ⟨(hessian_isSelfAdjoint f x hf).sub
      ((IsSelfAdjoint.all m).smul (IsSelfAdjoint.one _)), ?_⟩
    intro v
    -- The assumed lower bound is exactly nonnegativity after subtracting `m I`.
    specialize hquad v
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    linarith

/-- An upper Loewner bound on the Hessian matrix is equivalent to the corresponding quadratic-form
bound on the Hessian operator. -/
theorem upperBound_hessianMatrix_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (M : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    (M • 1 - hessianMatrix f x).PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin 2),
        inner ℝ (hessian f x v) v ≤ M * ‖v‖ ^ 2 := by
  -- Convert the matrix inequality into positivity of `M I - Hessian`.
  rw [← Matrix.isPositive_toEuclideanCLM_iff]
  simp only [map_sub, map_smul, map_one, toEuclideanCLM_hessianMatrix]
  rw [ContinuousLinearMap.isPositive_iff']
  constructor
  · rintro ⟨_, hquad⟩ v
    -- Expanding the shifted quadratic form gives the stated scalar upper bound.
    have hv := hquad v
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq] at hv
    linarith
  · intro hquad
    refine ⟨((IsSelfAdjoint.all M).smul (IsSelfAdjoint.one _)).sub
      (hessian_isSelfAdjoint f x hf), ?_⟩
    intro v
    -- The assumed upper bound is exactly nonnegativity after subtracting the Hessian.
    specialize hquad v
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    linarith

/-- The gradient transforms contravariantly under an orthogonal change of frame. -/
theorem gradient_comp_linearIsometry (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ f (Q y)) x = Q.symm (gradient f (Q x)) := by
  have hgrad := (Q : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2)).comp_right_gradient f x
  change gradient (fun y ↦ f (Q y)) x =
    (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint
      (gradient f (Q x)) at hgrad
  simpa only [Q.adjoint_eq_symm, LinearIsometryEquiv.coe_coe''] using hgrad

/-- The Hessian transforms by orthogonal conjugation under a change of frame. -/
theorem hessian_comp_linearIsometry (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (hf : ContDiffAt ℝ 2 f (Q x)) :
    hessian (fun y ↦ f (Q y)) x =
      (Q.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
        hessian f (Q x) ∘L
          (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hgrad : DifferentiableAt ℝ (gradient f) (Q x) :=
    (hf.gradient_succ (n := 1)).differentiableAt one_ne_zero
  have hHessian := (Q : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2)).comp_right_hessian f x hgrad
  rw [ContinuousLinearMap.pullback_def] at hHessian
  change _root_.hessian (fun y ↦ f (Q y)) x =
    (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint ∘L
      _root_.hessian f (Q x) ∘L
        (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) at hHessian
  simpa only [EuclideanPlane.hessian, _root_.hessian_def, Q.adjoint_eq_symm] using
    hHessian

/-- The Hessian of half the squared distance from `C` plus `Ψ` is the identity operator plus
the Hessian of `Ψ`. -/
theorem hessian_sqNorm_add (C : EuclideanSpace ℝ (Fin 2))
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (hΨ : ContDiffAt ℝ 2 Ψ z) :
    hessian (fun x ↦ (1 / 2 : ℝ) * ‖x - C‖ ^ 2 + Ψ x) z = 1 + hessian Ψ z := by
  simpa only [EuclideanPlane.hessian, _root_.hessian_def] using
    HessianPerturbation.hessian_halfNormSq_sub_add C Ψ z hΨ

/-- A norm bound on the perturbation Hessian bounds the Hessian matrix of half the squared
distance plus the perturbation between the corresponding scalar identity matrices. -/
theorem hessianMatrix_sqNorm_add_bounds_of_norm_le (C : EuclideanSpace ℝ (Fin 2))
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (h_norm : ‖hessian Ψ z‖ ≤ η) :
    (hessianMatrix (fun x ↦ (1 / 2 : ℝ) * ‖x - C‖ ^ 2 + Ψ x) z -
      (1 - η) • 1).PosSemidef ∧
    ((1 + η) • 1 -
      hessianMatrix (fun x ↦ (1 / 2 : ℝ) * ‖x - C‖ ^ 2 + Ψ x) z).PosSemidef := by
  -- The total function is `C²`, so both matrix Loewner characterizations apply.
  have htotal : ContDiffAt ℝ 2
      (fun x ↦ (1 / 2 : ℝ) * ‖x - C‖ ^ 2 + Ψ x) z :=
    HessianPerturbation.contDiffAt_halfNormSq_sub_add C Ψ z hΨ
  have hbounds := ContinuousLinearMap.inner_apply_bounds_of_norm_le
    (hessian Ψ z) η h_norm
  constructor
  · rw [lowerBound_hessianMatrix_iff _ _ _ htotal]
    intro v
    -- Insert `Hessian(total) = I + Hessian(Ψ)` and use the lower norm bound.
    rw [hessian_sqNorm_add C Ψ z hΨ, add_apply,
      one_apply_eq_self, inner_add_left, real_inner_self_eq_norm_sq]
    linarith [((hbounds v).1)]
  · rw [upperBound_hessianMatrix_iff _ _ _ htotal]
    intro v
    -- The upper norm bound gives the other scalar identity shift.
    rw [hessian_sqNorm_add C Ψ z hΨ, add_apply,
      one_apply_eq_self, inner_add_left, real_inner_self_eq_norm_sq]
    linarith [((hbounds v).2)]

end EuclideanPlane
