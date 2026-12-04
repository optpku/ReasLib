/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

/-!
# Euclidean trust-region subproblem

A subproblem pairs a quadratic step model with a symmetric Hessian
approximation and a positive radius. An exact solution minimizes the
model over the closed Euclidean ball of feasible steps and therefore
maximizes predicted reduction there. The module relates feasible steps
to the ball translated to the current iterate and defines the actual
reduction, predicted reduction, and their ratio.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A Euclidean trust-region subproblem specifies the quadratic step model
`q(s) = f₀ + gᵀ s + (1 / 2) sᵀ B s` with a symmetric matrix `B` and a positive radius.
The center is supplied separately when translating the trust region or computing the actual
reduction of an objective. -/
structure TrustRegion.SubproblemData (n : ℕ) where
  fAtCenter : ℝ
  gradient : EuclideanSpace ℝ (Fin n)
  hessianApprox : Matrix (Fin n) (Fin n) ℝ
  hessianApprox_symm : hessianApprox.IsSymm
  radius : ℝ
  radius_pos : 0 < radius

/-- Replaces the trust-region radius with a supplied positive radius while preserving the
quadratic model. -/
def TrustRegion.SubproblemData.withRadius
    (P : TrustRegion.SubproblemData n) (radius : ℝ) (radius_pos : 0 < radius) :
    TrustRegion.SubproblemData n :=
  { P with radius := radius, radius_pos := radius_pos }

/-- The data of the Euclidean trust-region subproblem in dimension `n`. -/
abbrev TrustRegionSubproblem (n : ℕ) := TrustRegion.SubproblemData n

/-- The quadratic model attached to a trust-region subproblem. -/
def TrustRegionSubproblem.quadraticModel
    (P : TrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.fAtCenter + dotProduct P.gradient.ofLp s.ofLp +
    (1 / 2 : ℝ) * dotProduct s.ofLp (P.hessianApprox.mulVec s.ofLp)

/-- Expanding the quadratic model gives the usual `f(x_k) + g_kᵀ s + (1 / 2) sᵀ B_k s`
formula. -/
theorem TrustRegionSubproblem.quadraticModel_eq
    (P : TrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    P.quadraticModel s =
      P.fAtCenter + dotProduct P.gradient.ofLp s.ofLp +
        (1 / 2 : ℝ) * dotProduct s.ofLp (P.hessianApprox.mulVec s.ofLp) := rfl

/-- The quadratic model increment along the line
`sStar + t d` separates into the linear residual term and the quadratic curvature term. -/
lemma TrustRegionSubproblem.quadraticModel_increment_eq
    (P : TrustRegionSubproblem n) (sStar d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    P.quadraticModel (sStar + t • d) - P.quadraticModel sStar =
      t * dotProduct P.gradient.ofLp d.ofLp +
        t * dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp) +
        (1 / 2 : ℝ) * t ^ 2 * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) := by
  -- Expand the quadratic model and merge the mixed Hessian terms using symmetry of `B`.
  have hsymm :
      dotProduct sStar.ofLp (P.hessianApprox.mulVec d.ofLp) =
        dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp) := by
    simpa only [P.hessianApprox_symm.eq] using
      (Matrix.dotProduct_transpose_mulVec P.hessianApprox sStar.ofLp d.ofLp)
  simp [TrustRegionSubproblem.quadraticModel_eq, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, Matrix.mulVec_add,
    Matrix.mulVec_smul, hsymm]
  ring

/-- Evaluating the trust-region quadratic model at the zero step returns `f(x_k)`. -/
theorem TrustRegionSubproblem.quadraticModel_zero (P : TrustRegionSubproblem n) :
    P.quadraticModel 0 = P.fAtCenter := by
  simp [TrustRegionSubproblem.quadraticModel]

/-- The feasible set of the trust-region subproblem is the closed ball `‖s‖ ≤ Δ_k` in step
space. -/
def TrustRegionSubproblem.feasibleSet (P : TrustRegionSubproblem n) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 P.radius

/-- Membership in the feasible set is exactly the trust-region norm constraint. -/
theorem TrustRegionSubproblem.mem_feasibleSet_iff
    (P : TrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    s ∈ P.feasibleSet ↔ ‖s‖ ≤ P.radius := by
  simp [TrustRegionSubproblem.feasibleSet]

/-- A step solves the trust-region subproblem when it is feasible and minimizes the quadratic
model on the trust region, as expressed by `IsMinOn`. -/
def TrustRegionSubproblem.IsSolution
    (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  sStar ∈ P.feasibleSet ∧ IsMinOn P.quadraticModel P.feasibleSet sStar

/-- Unfolding `P.IsSolution sStar` gives feasibility together with minimization of the quadratic
model on the trust region. -/
theorem TrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn
    (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔
      sStar ∈ P.feasibleSet ∧ IsMinOn P.quadraticModel P.feasibleSet sStar :=
  Iff.rfl

/-- Membership in the translated trust region `closedBall x_k Δ_k` is exactly the centered norm
constraint `‖x - x_k‖ ≤ Δ_k`. -/
theorem TrustRegionSubproblem.mem_closedBall_iff (P : TrustRegionSubproblem n)
    (center x : EuclideanSpace ℝ (Fin n)) :
    x ∈ Metric.closedBall center P.radius ↔ ‖x - center‖ ≤ P.radius := by
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- Translating the feasible set by the current iterate `x_k` gives the trust region
`closedBall x_k Δ_k`. -/
theorem TrustRegionSubproblem.center_add_mem_closedBall_iff
    (P : TrustRegionSubproblem n) (center s : EuclideanSpace ℝ (Fin n)) :
    center + s ∈ Metric.closedBall center P.radius ↔ s ∈ P.feasibleSet := by
  rw [TrustRegionSubproblem.mem_closedBall_iff, TrustRegionSubproblem.mem_feasibleSet_iff]
  simp

/-- The actual reduction is `f(x_k) - f(x_k + s_k)`. -/
def TrustRegionSubproblem.actualReduction
    (center : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f center - f (center + sk)

/-- Expanding `actualReduction` gives `f(x_k) - f(x_k + s_k)`. -/
theorem TrustRegionSubproblem.actualReduction_eq_sub
    (center : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sk : EuclideanSpace ℝ (Fin n)) :
    TrustRegionSubproblem.actualReduction center f sk = f center - f (center + sk) := rfl

/-- The predicted reduction is `q^(k) (0) - q^(k) (s_k)`. -/
def TrustRegionSubproblem.predictedReduction
    (P : TrustRegionSubproblem n) (sk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.quadraticModel 0 - P.quadraticModel sk

/-- Expanding `predictedReduction` gives `q^(k) (0) - q^(k) (s_k)`. -/
theorem TrustRegionSubproblem.predictedReduction_eq
    (P : TrustRegionSubproblem n) (sk : EuclideanSpace ℝ (Fin n)) :
    P.predictedReduction sk = P.quadraticModel 0 - P.quadraticModel sk := rfl

/-- An exact trust-region solution achieves at least as much predicted reduction as any
feasible comparison step. -/
theorem TrustRegionSubproblem.predictedReduction_le_of_isSolution
    (P : TrustRegionSubproblem n) {sk s : EuclideanSpace ℝ (Fin n)}
    (hsol : P.IsSolution sk) (hs : s ∈ P.feasibleSet) :
    P.predictedReduction s ≤ P.predictedReduction sk := by
  have hmodel : P.quadraticModel sk ≤ P.quadraticModel s :=
    (isMinOn_iff.mp hsol.2) s hs
  simpa only [TrustRegionSubproblem.predictedReduction_eq] using
    sub_le_sub_left hmodel (P.quadraticModel 0)

/-- The Euclidean operator norm `‖B_k‖₂` of the Hessian approximation. -/
def TrustRegionSubproblem.hessianOperatorNorm (P : TrustRegionSubproblem n) : ℝ :=
  ‖P.hessianApprox‖

/-- Expanding `hessianOperatorNorm` gives the matrix operator norm of `B_k`. -/
theorem TrustRegionSubproblem.hessianOperatorNorm_eq (P : TrustRegionSubproblem n) :
    P.hessianOperatorNorm = ‖P.hessianApprox‖ :=
  rfl

/-- The trust-region agreement ratio is the quotient of actual and predicted reductions. -/
def TrustRegionSubproblem.reductionRatio
    (P : TrustRegionSubproblem n) (center : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TrustRegionSubproblem.actualReduction center f sk / P.predictedReduction sk

/-- Expanding `reductionRatio` gives the usual ratio `Ared_k / Pred_k`. -/
theorem TrustRegionSubproblem.reductionRatio_eq
    (P : TrustRegionSubproblem n) (center : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sk : EuclideanSpace ℝ (Fin n)) :
    P.reductionRatio center f sk =
      TrustRegionSubproblem.actualReduction center f sk / P.predictedReduction sk := rfl
