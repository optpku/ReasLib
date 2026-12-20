/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Optimization.Constraints.MixedConstraint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Stationarity for nonsmooth exact penalties

The stationarity condition asks whether the weighted adjoint image of a
subgradient of the penalty kernel at zero cancels the objective gradient.
For a nonnegative weight, the condition bounds the gradient norm by the
weight times the operator norm of the violation derivative times the greatest
subgradient norm. A strict violation of this bound rules out stationarity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.6.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.Constraints

section DerivativeData

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The penalty stationarity set consists of the objective gradient plus the weighted
adjoint of the constraint-violation derivative applied to subgradients of `h` at zero. -/
def penaltyStationaritySubgradient
    (h : F → ℝ) (σ : ℝ)
    (objectiveGradient : E) (constraintViolationDeriv : E →L[ℝ] F) : Set E :=
  {g | ∃ v : F, (∀ y : F, h y ≥ h 0 + inner ℝ v y) ∧
      g = objectiveGradient + σ • (constraintViolationDeriv.adjoint v)}

/-- Penalty stationarity for the given derivative data means that the penalty stationarity
set contains zero. -/
def IsPenaltyStationary
    (h : F → ℝ) (σ : ℝ)
    (objectiveGradient : E) (constraintViolationDeriv : E →L[ℝ] F) : Prop :=
  (0 : E) ∈ penaltyStationaritySubgradient h σ objectiveGradient constraintViolationDeriv

/-- Membership in the penalty stationarity set is witnessed by a global affine support to
`h` at zero whose weighted adjoint image, translated by the objective gradient, equals `g`. -/
@[simp] theorem mem_penaltyStationaritySubgradient_iff
    (h : F → ℝ) (g : E) (σ : ℝ)
    (objectiveGradient : E) (constraintViolationDeriv : E →L[ℝ] F) :
    g ∈ penaltyStationaritySubgradient h σ objectiveGradient constraintViolationDeriv ↔
      ∃ v : F, (∀ y : F, h y ≥ h 0 + inner ℝ v y) ∧
        g = objectiveGradient + σ • (constraintViolationDeriv.adjoint v) :=
  Iff.rfl

/-- The penalty stationarity set is the affine image of the vector subdifferential of
`h` at zero under the weighted adjoint map translated by the objective gradient. -/
theorem penaltyStationaritySubgradient_eq_image
    (h : F → ℝ) (σ : ℝ)
    (objectiveGradient : E) (constraintViolationDeriv : E →L[ℝ] F) :
    penaltyStationaritySubgradient h σ objectiveGradient constraintViolationDeriv =
      (fun v ↦ objectiveGradient + σ • (constraintViolationDeriv.adjoint v)) ''
        innerProductSubdifferentialAt h 0 := by
  ext g
  simp only [mem_penaltyStationaritySubgradient_iff, Set.mem_image,
    mem_innerProductSubdifferentialAt_iff_affine_support, sub_zero]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ eq_comm

/-- The penalty stationarity predicate is equivalent to zero membership in the
adjoint-image stationarity set for the given derivative data. -/
@[simp] theorem isPenaltyStationary_iff
    (h : F → ℝ) (σ : ℝ)
    (objectiveGradient : E) (constraintViolationDeriv : E →L[ℝ] F) :
    IsPenaltyStationary h σ objectiveGradient constraintViolationDeriv ↔
      (0 : E) ∈
        penaltyStationaritySubgradient h σ objectiveGradient constraintViolationDeriv :=
  Iff.rfl

/-- Under penalty stationarity with nonnegative weight `σ`, the objective gradient norm
is bounded by `σ` times the derivative operator norm times the greatest subgradient norm
`T` of `h` at zero. -/
theorem norm_gradient_le_of_isPenaltyStationary
    (h : F → ℝ) (σ T : ℝ) (objectiveGradient : E)
    (constraintViolationDeriv : E →L[ℝ] F)
    (h_stationary : IsPenaltyStationary h σ objectiveGradient constraintViolationDeriv)
    (hT : IsGreatest (subgradientNormsAtZero h) T)
    (hσ_nonneg : 0 ≤ σ) :
    ‖objectiveGradient‖ ≤ σ * ‖constraintViolationDeriv‖ * T := by
  rw [isPenaltyStationary_iff, mem_penaltyStationaritySubgradient_iff] at h_stationary
  obtain ⟨v, hv, hgrad⟩ := h_stationary
  have hv_le : ‖v‖ ≤ T :=
    hT.2 ((mem_subgradientNormsAtZero_iff h ‖v‖).2 ⟨v, hv, rfl⟩)
  let A := constraintViolationDeriv
  have hgrad_eq : objectiveGradient = -(σ • (A.adjoint v)) :=
    eq_neg_of_add_eq_zero_left hgrad.symm
  have hadjoint_norm : ‖A.adjoint‖ = ‖A‖ :=
    ContinuousLinearMap.adjoint.norm_map A
  calc
    ‖objectiveGradient‖ = ‖σ • (A.adjoint v)‖ := by
      rw [hgrad_eq, norm_neg]
    _ = σ * ‖A.adjoint v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ_nonneg]
    _ ≤ σ * (‖A.adjoint‖ * ‖v‖) := by
      exact mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm v) hσ_nonneg
    _ = σ * (‖A‖ * ‖v‖) := by rw [hadjoint_norm]
    _ ≤ σ * (‖A‖ * T) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv_le (norm_nonneg A)) hσ_nonneg
    _ = σ * ‖constraintViolationDeriv‖ * T := by
      simp only [A, mul_assoc]

/-- If the nonnegative penalty weight times the derivative operator norm is strictly
below the objective gradient norm divided by the positive greatest subgradient norm
`T` of `h` at zero, the derivative data cannot be penalty stationary. -/
theorem not_isPenaltyStationary_of_mul_norm_lt
    (h : F → ℝ) (σ T : ℝ) (objectiveGradient : E)
    (constraintViolationDeriv : E →L[ℝ] F)
    (hT : IsGreatest (subgradientNormsAtZero h) T)
    (hσ_nonneg : 0 ≤ σ)
    (hT_pos : 0 < T)
    (hσ : σ * ‖constraintViolationDeriv‖ < ‖objectiveGradient‖ / T) :
    ¬ IsPenaltyStationary h σ objectiveGradient constraintViolationDeriv := by
  intro h_stationary
  have h_le :=
    norm_gradient_le_of_isPenaltyStationary
      h σ T objectiveGradient constraintViolationDeriv h_stationary hT hσ_nonneg
  have h_lt : σ * ‖constraintViolationDeriv‖ * T < ‖objectiveGradient‖ :=
    (lt_div_iff₀ hT_pos).mp hσ
  exact (not_le_of_gt h_lt) h_le

end DerivativeData

namespace MixedConstraintProblem

variable {n m : ℕ}

/-- Pointwise exact-penalty stationarity uses the objective gradient and the Fréchet
derivative of the signed constraint violation at `xStar`. -/
def IsPenaltyStationaryAt
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsPenaltyStationary h σ
    (gradient problem.objective xStar) (fderiv ℝ problem.constraintViolation xStar)

/-- Pointwise exact-penalty stationarity is the derivative-data stationarity condition for
the objective gradient and signed constraint-violation derivative at `xStar`. -/
@[simp] theorem isPenaltyStationaryAt_iff
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    problem.IsPenaltyStationaryAt h σ xStar ↔
      IsPenaltyStationary h σ
        (gradient problem.objective xStar) (fderiv ℝ problem.constraintViolation xStar) :=
  Iff.rfl

/-- If `T` is the greatest subgradient norm of `h` at zero and the nonnegative penalty
weight times the signed violation derivative norm at `xStar` is strictly less than the
objective gradient norm divided by `T`, pointwise penalty stationarity fails at `xStar`. -/
theorem not_isPenaltyStationaryAt_of_mul_norm_lt
    (problem : MixedConstraintProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (σ T : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (hT : IsGreatest (subgradientNormsAtZero h) T)
    (hσ_nonneg : 0 ≤ σ)
    (hσ : σ * ‖fderiv ℝ problem.constraintViolation xStar‖ <
      ‖gradient problem.objective xStar‖ / T) :
    ¬ problem.IsPenaltyStationaryAt h σ xStar := by
  have hleft_nonneg : 0 ≤ σ * ‖fderiv ℝ problem.constraintViolation xStar‖ :=
    mul_nonneg hσ_nonneg (norm_nonneg _)
  have h_rhs_pos : 0 < ‖gradient problem.objective xStar‖ / T :=
    lt_of_le_of_lt hleft_nonneg hσ
  have hT_pos : 0 < T := by
    by_contra hT_pos
    have h_rhs_nonpos : ‖gradient problem.objective xStar‖ / T ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (le_of_not_gt hT_pos)
    exact (not_le_of_gt h_rhs_pos) h_rhs_nonpos
  exact
    not_isPenaltyStationary_of_mul_norm_lt
      h σ T (gradient problem.objective xStar) (fderiv ℝ problem.constraintViolation xStar)
      hT hσ_nonneg hT_pos hσ

end MixedConstraintProblem

end ReasLib.Optimization.Constraints
