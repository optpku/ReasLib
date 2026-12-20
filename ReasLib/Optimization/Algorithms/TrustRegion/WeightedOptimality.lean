/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.WeightedSubproblem
public import ReasLib.Optimization.Algorithms.TrustRegion.Optimality

/-!
# Optimality for weighted trust-region subproblems

A step minimizes the quadratic model on the ellipsoid `‖D s‖₂ ≤ Δ` exactly
when it admits a nonnegative multiplier `λ` with stationarity, feasibility,
complementarity, and positive semidefiniteness of `B + λ Dᵀ D`.
The change of variables `y = D s` transfers these conditions to the
Euclidean-ball problem, with the two shifted Hessians related by congruence.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- The shifted Hessian in the generalized KKT condition is `B + λ Dᵀ D`. -/
def GeneralizedTrustRegionSubproblem.shiftedHessian
    (P : GeneralizedTrustRegionSubproblem n) (lambdaStar : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.hessianApprox + lambdaStar • (P.scalingMatrix.transpose * P.scalingMatrix)

/-- An optimality multiplier for `sStar` satisfies the weighted trust-region KKT conditions for
the generalized trust-region subproblem `P`. -/
structure GeneralizedTrustRegionSubproblem.IsOptimalityMultiplier
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) (lambdaStar : ℝ) : Prop where
  nonneg : 0 ≤ lambdaStar
  stationarity : (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp
  feasible : P.weightedNorm sStar ≤ P.radius
  complementarity : lambdaStar * (P.radius - P.weightedNorm sStar) = 0
  posSemidef : (P.shiftedHessian lambdaStar).PosSemidef

/-- Assembles an optimality multiplier certificate from nonnegativity, stationarity,
weighted feasibility, complementarity, and positive semidefiniteness of the shifted Hessian. -/
def GeneralizedTrustRegionSubproblem.IsOptimalityMultiplier.ofConditions
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) (lambdaStar : ℝ)
    (hNonneg : 0 ≤ lambdaStar)
    (hStationarity : (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp)
    (hFeasible : P.weightedNorm sStar ≤ P.radius)
    (hComplementarity : lambdaStar * (P.radius - P.weightedNorm sStar) = 0)
    (hPosSemidef : (P.shiftedHessian lambdaStar).PosSemidef) :
    P.IsOptimalityMultiplier sStar lambdaStar :=
  { nonneg := hNonneg
    stationarity := hStationarity
    feasible := hFeasible
    complementarity := hComplementarity
    posSemidef := hPosSemidef }

/-- Expanding `P.IsOptimalityMultiplier sStar λ` gives the weighted trust-region KKT clauses. -/
theorem GeneralizedTrustRegionSubproblem.isOptimalityMultiplier_iff
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) (lambdaStar : ℝ) :
    P.IsOptimalityMultiplier sStar lambdaStar ↔
      0 ≤ lambdaStar ∧
      (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp ∧
      P.weightedNorm sStar ≤ P.radius ∧
      lambdaStar * (P.radius - P.weightedNorm sStar) = 0 ∧
      (P.shiftedHessian lambdaStar).PosSemidef := by
  constructor
  · intro hMultiplier
    exact ⟨hMultiplier.nonneg, hMultiplier.stationarity, hMultiplier.feasible,
      hMultiplier.complementarity, hMultiplier.posSemidef⟩
  · rintro ⟨hNonneg, hStationarity, hFeasible, hComplementarity, hPosSemidef⟩
    exact IsOptimalityMultiplier.ofConditions P sStar lambdaStar
      hNonneg hStationarity hFeasible hComplementarity hPosSemidef

/-- The standardized shifted Hessian is the conjugate of the
weighted shifted Hessian by `D⁻¹`. -/
theorem GeneralizedTrustRegionSubproblem.standardized_shiftedHessian_eq_conjugate
    (P : GeneralizedTrustRegionSubproblem n) (lambdaStar : ℝ) :
    P.toTrustRegionSubproblem.shiftedHessian lambdaStar =
      P.scalingMatrixInv.transpose * (P.shiftedHessian lambdaStar) * P.scalingMatrixInv := by
  -- Expand both shifted Hessians and simplify the conjugated metric term to the identity.
  have hInvTransposeMul :
      P.scalingMatrixInv.transpose * P.scalingMatrix.transpose = 1 := by
    simpa using congrArg Matrix.transpose P.scalingMatrix_mul_inv
  have hMetric :
      P.scalingMatrixInv.transpose *
          (P.scalingMatrix.transpose * P.scalingMatrix) *
          P.scalingMatrixInv =
        1 := by
    -- The weighted metric term collapses to the identity after conjugation by `D⁻¹`.
    calc
      P.scalingMatrixInv.transpose *
          (P.scalingMatrix.transpose * P.scalingMatrix) *
          P.scalingMatrixInv
        = (P.scalingMatrixInv.transpose * P.scalingMatrix.transpose) *
            (P.scalingMatrix * P.scalingMatrixInv) := by
            simp [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) * 1 := by
            rw [hInvTransposeMul, P.scalingMatrix_mul_inv]
      _ = 1 := by
            simp
  unfold TrustRegionSubproblem.shiftedHessian GeneralizedTrustRegionSubproblem.shiftedHessian
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMetric]
  rfl

/-- Applying the standardized shifted Hessian to `D s`
matches applying `D⁻ᵀ` to the weighted shifted Hessian action on `s`. -/
theorem GeneralizedTrustRegionSubproblem.standardized_shiftedHessian_mul_standardizeStep
    (P : GeneralizedTrustRegionSubproblem n) (lambdaStar : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    (P.toTrustRegionSubproblem.shiftedHessian lambdaStar).mulVec (P.standardizeStep s).ofLp =
      P.scalingMatrixInv.transpose.mulVec ((P.shiftedHessian lambdaStar).mulVec s.ofLp) := by
  -- Evaluate the conjugated shifted Hessian on `D s` and simplify `D⁻¹ (D s) = s`.
  rw [P.standardized_shiftedHessian_eq_conjugate, P.standardizeStep_ofLp,
    ← Matrix.mulVec_mulVec, P.scalingMatrixInv_mulVec_scalingMatrix_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Positive semidefiniteness of the shifted Hessian is
invariant under the invertible conjugation that standardizes the trust region. -/
theorem GeneralizedTrustRegionSubproblem.standardized_shiftedHessian_posSemidef_iff
    (P : GeneralizedTrustRegionSubproblem n) (lambdaStar : ℝ) :
    (P.toTrustRegionSubproblem.shiftedHessian lambdaStar).PosSemidef ↔
      (P.shiftedHessian lambdaStar).PosSemidef := by
  -- Positive semidefiniteness is invariant under invertible real transpose-conjugation.
  rw [P.standardized_shiftedHessian_eq_conjugate]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
      (x := P.shiftedHessian lambdaStar) (U := P.scalingMatrixInv)
      (P.scalingMatrixInv_isUnit))

/-- A step `sStar` solves the generalized trust-region subproblem
`min f + gᵀ s + (1 / 2) sᵀ B s` subject to `‖D s‖₂ ≤ Δ` if and only if there is an
multiplier `λStar` satisfying the weighted trust-region KKT conditions. -/
theorem GeneralizedTrustRegionSubproblem.isSolution_iff_exists_multiplier
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔
      ∃ lambdaStar : ℝ,
        0 ≤ lambdaStar ∧
        (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp ∧
        P.weightedNorm sStar ≤ P.radius ∧
        lambdaStar * (P.radius - P.weightedNorm sStar) = 0 ∧
        (P.shiftedHessian lambdaStar).PosSemidef := by
  -- Transport the problem to the standardized trust region, apply ball-constrained optimality there, and
  -- then rewrite each KKT clause back through the change of variables `y = D s`.
  rw [P.isSolution_iff_standardized_isSolution,
    TrustRegionSubproblem.isSolution_iff_exists_multiplier]
  constructor
  · rintro ⟨lambdaStar, hNonneg, hStationarity, hFeasible, hComplementarity, hPosSemidef⟩
    have hTransposeInvMul :
        P.scalingMatrix.transpose * P.scalingMatrixInv.transpose = 1 := by
      simpa using congrArg Matrix.transpose P.scalingMatrixInv_mul
    have hScaledStationarity :
        P.scalingMatrixInv.transpose.mulVec ((P.shiftedHessian lambdaStar).mulVec sStar.ofLp) =
          -P.scalingMatrixInv.transpose.mulVec P.gradient.ofLp := by
      calc
        P.scalingMatrixInv.transpose.mulVec ((P.shiftedHessian lambdaStar).mulVec sStar.ofLp)
          = (P.toTrustRegionSubproblem.shiftedHessian lambdaStar).mulVec
              (P.standardizeStep sStar).ofLp := by
              symm
              exact P.standardized_shiftedHessian_mul_standardizeStep lambdaStar sStar
        _ = (-P.toTrustRegionSubproblem.gradient).ofLp := by
              simpa using hStationarity
        _ = -P.scalingMatrixInv.transpose.mulVec P.gradient.ofLp := by
              simp [GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem]
    have hRawStationarity :
        (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp := by
      have hApplyTranspose :=
        congrArg (fun v : Fin n → ℝ ↦ P.scalingMatrix.transpose.mulVec v) hScaledStationarity
      change P.scalingMatrix.transpose.mulVec
          (P.scalingMatrixInv.transpose.mulVec ((P.shiftedHessian lambdaStar).mulVec sStar.ofLp)) =
        P.scalingMatrix.transpose.mulVec (-P.scalingMatrixInv.transpose.mulVec P.gradient.ofLp)
        at hApplyTranspose
      simpa only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        hTransposeInvMul, Matrix.one_mulVec, one_mul] using hApplyTranspose
    exact ⟨lambdaStar, hNonneg, hRawStationarity,
      by simpa [P.norm_standardizeStep_eq_weightedNorm,
        GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem] using hFeasible,
      by simpa [P.norm_standardizeStep_eq_weightedNorm,
        GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem] using hComplementarity,
      (P.standardized_shiftedHessian_posSemidef_iff lambdaStar).mp hPosSemidef⟩
  · rintro ⟨lambdaStar, hNonneg, hStationarity, hFeasible, hComplementarity, hPosSemidef⟩
    refine ⟨lambdaStar, hNonneg, ?_, ?_, ?_,
      (P.standardized_shiftedHessian_posSemidef_iff lambdaStar).2 hPosSemidef⟩
    · calc
        (P.toTrustRegionSubproblem.shiftedHessian lambdaStar).mulVec (P.standardizeStep sStar).ofLp
          = P.scalingMatrixInv.transpose.mulVec ((P.shiftedHessian lambdaStar).mulVec sStar.ofLp) :=
              P.standardized_shiftedHessian_mul_standardizeStep lambdaStar sStar
        _ = P.scalingMatrixInv.transpose.mulVec (-P.gradient.ofLp) := by
              simpa using congrArg (fun v : Fin n → ℝ ↦ P.scalingMatrixInv.transpose.mulVec v)
                hStationarity
        _ = (-P.toTrustRegionSubproblem.gradient).ofLp := by
              simp [GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem, Matrix.mulVec_neg]
    · simpa [P.norm_standardizeStep_eq_weightedNorm,
        GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem] using hFeasible
    · simpa [P.norm_standardizeStep_eq_weightedNorm,
        GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem] using hComplementarity

/-- A step solves the weighted trust-region problem exactly when it admits an optimality
multiplier satisfying the bundled KKT conditions. -/
theorem GeneralizedTrustRegionSubproblem.isSolution_iff_exists_optimalityMultiplier
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔
      ∃ lambdaStar : ℝ, P.IsOptimalityMultiplier sStar lambdaStar := by
  rw [isSolution_iff_exists_multiplier]
  constructor
  · rintro ⟨lambdaStar, hNonneg, hStationarity, hFeasible, hComplementarity, hPosSemidef⟩
    exact
      ⟨lambdaStar,
        IsOptimalityMultiplier.ofConditions P sStar lambdaStar
          hNonneg hStationarity hFeasible hComplementarity hPosSemidef⟩
  · rintro ⟨lambdaStar, hMultiplier⟩
    exact
      ⟨lambdaStar, hMultiplier.nonneg, hMultiplier.stationarity, hMultiplier.feasible,
        hMultiplier.complementarity, hMultiplier.posSemidef⟩
