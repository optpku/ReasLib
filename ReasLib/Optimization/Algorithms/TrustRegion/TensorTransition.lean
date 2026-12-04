/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.MatrixWitness
public import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem
public import ReasLib.LinearAlgebra.ThirdOrderTensor.Interpolation
public import ReasLib.Analysis.InnerProductSpace.FourthOrderTensor.Interpolation
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
# A tensor-method trust-region transition

Linearly independent points selected from recent history supply interpolation
conditions for third- and fourth-order tensors. The transition also records
a quadratic trust-region model whose gradient and Hessian agree with those
of the objective at the current point.

The next point is chosen by comparing the objective values at the tensor
and quadratic trial points, with ties favoring the tensor trial. The chosen
branch also supplies the next trust-region radius.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

section

variable {n p : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Tensor3N" => ThirdOrderTensor n
local notation "Tensor4N" => _root_.Tensor4 n

/-- Chapter06 Algorithm 6.3.6: a single non-stopping tensor-method transition on `ℝ^n` from the
current state `xc`, together with the `Nat.nthRoot 3 n` most recent past points, to the Step
`7`-`8` update determined by Steps `3`-`6`. Step `3` selects `p` recent points; Step `4`
supplies the interpolation right-hand sides from which the chapter's canonical tensors `Tc` and
`Vc` are derived; Step `5` records the tensor-model trial data `dT` and `ΔT`; and Step `6`
records the canonical quadratic trust-region subproblem together with its source-facing gradient
and Hessian compatibility with `f` at `xc`, its trial step `dN`, and the updated radius `ΔN`.
The next iterate, next radius, and next objective value are then derived from this source-facing
data by the branch comparison in Step `7`. The selected interpolation family is stored through
its linear independence, and the distinctness of the selected indices is derived from that owner
data rather than stored separately. -/
structure TensorMethodTransition (n p : ℕ) where
  f : EuclideanSpace ℝ (Fin n) → ℝ
  xc : EuclideanSpace ℝ (Fin n)
  quadraticSubproblem : TrustRegionSubproblem n
  quadraticSubproblem_fAtCenter_eq : quadraticSubproblem.fAtCenter = f xc
  hasGradientAt : HasGradientAt f quadraticSubproblem.gradient xc
  hasHessianApproxAt : HasHessianMatrixAt f xc quadraticSubproblem.hessianApprox
  recentPastPoint : Fin (Nat.nthRoot 3 n) → EuclideanSpace ℝ (Fin n)
  selectedPastIndex : Fin p → Fin (Nat.nthRoot 3 n)
  selectedPastPoint_linearIndependent :
    LinearIndependent ℝ (fun i ↦ recentPastPoint (selectedPastIndex i))
  tensorInterpolationData : Fin p → EuclideanSpace ℝ (Fin n)
  quarticInterpolationData : EuclideanSpace ℝ (Fin p)
  dT : EuclideanSpace ℝ (Fin n)
  ΔT : ℝ
  dN : EuclideanSpace ℝ (Fin n)
  ΔN : ℝ
  tensorRadius_pos : 0 < ΔT
  quadraticRadius_pos : 0 < ΔN
  quadraticStep_feasible :
    dN ∈ (quadraticSubproblem.feasibleSet : Set (EuclideanSpace ℝ (Fin n)))

namespace TensorMethodTransition

/-- Step `6` records the exact gradient used by the quadratic trust-region subproblem. -/
theorem gradient_eq_quadraticSubproblem_gradient (A : TensorMethodTransition n p) :
    gradient A.f A.xc = A.quadraticSubproblem.gradient :=
  A.hasGradientAt.gradient

/-- Step `6` records that the trust-region Hessian matrix is a genuine Hessian matrix witness for
`f` at `xc`. -/
theorem hasHessianMatrixAt (A : TensorMethodTransition n p) :
    HasHessianMatrixAt A.f A.xc A.quadraticSubproblem.hessianApprox :=
  A.hasHessianApproxAt

/-- Step `6` identifies the trust-region Hessian matrix with the upstream Chapter 3 matrix bridge
`ConvexAnalysis.hessian`. -/
theorem hessianApprox_eq_hessianMatrixAt (A : TensorMethodTransition n p) :
    A.quadraticSubproblem.hessianApprox = ConvexAnalysis.hessian A.f A.xc :=
  A.hasHessianMatrixAt.eq_hessianMatrixAt

/-- Converting the Step `6` matrix identification back to a continuous linear map recovers the
canonical Hessian owner `hessianAt f xc`. -/
theorem hessianAt_eq_hessianApprox (A : TensorMethodTransition n p) :
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        A.quadraticSubproblem.hessianApprox) =
      hessianAt A.f A.xc := by
  exact A.hasHessianMatrixAt.toEuclideanCLM_eq_hessianAt

/-- Re-expressing the source-facing Hessian identification as a derivative statement recovers the
usual matrix-Hessian bridge for the Step `6` quadratic model. -/
theorem hasHessianAt (A : TensorMethodTransition n p) :
    HasFDerivAt (gradient A.f)
      (((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        A.quadraticSubproblem.hessianApprox))
      A.xc := by
  exact A.hasHessianMatrixAt

/-- The `i`th selected past point is chosen from the `Nat.nthRoot 3 n` most recent past points by
the Step `3` selection map `selectedPastIndex`. -/
def selectedPastPoint (A : TensorMethodTransition n p) (i : Fin p) : Point :=
  A.recentPastPoint (A.selectedPastIndex i)

/-- Expanding `selectedPastPoint` shows that it is the recent past point at the selected index. -/
theorem selectedPastPoint_eq (A : TensorMethodTransition n p) (i : Fin p) :
    A.selectedPastPoint i = A.recentPastPoint (A.selectedPastIndex i) := rfl

/-- Step `3` chooses `p` pairwise distinct indices from the recent-point window. -/
theorem injective_selectedPastIndex (A : TensorMethodTransition n p) :
    Function.Injective A.selectedPastIndex := by
  intro i j hij
  apply A.selectedPastPoint_linearIndependent.injective
  simpa [selectedPastPoint_eq] using congrArg A.recentPastPoint hij

/-- Step `3` selects a linearly independent interpolation set from the recent-point window. -/
theorem linearIndependent_selectedPastPoint (A : TensorMethodTransition n p) :
    LinearIndependent ℝ A.selectedPastPoint := by
  change LinearIndependent ℝ (fun i ↦ A.recentPastPoint (A.selectedPastIndex i))
  exact A.selectedPastPoint_linearIndependent

/-- The Step `4` third-order interpolation tensor is the canonical least-norm interpolant attached
to the selected points and tensor interpolation data. -/
def Tc (A : TensorMethodTransition n p) : Tensor3N :=
  ThirdOrderTensor.gramInterpolant A.selectedPastPoint A.tensorInterpolationData

/-- The Step `4` fourth-order interpolation tensor is the canonical least-norm interpolant
attached to the selected points and quartic interpolation data. -/
def Vc (A : TensorMethodTransition n p) : Tensor4N :=
  Tensor4.Quartic.interpolant A.selectedPastPoint A.quarticInterpolationData

/-- The derived tensor `Tc` satisfies the interpolation conditions on the selected points. -/
theorem Tc_interpolates (A : TensorMethodTransition n p) :
    ThirdOrderTensor.Interpolates A.selectedPastPoint A.tensorInterpolationData A.Tc :=
  ThirdOrderTensor.gramInterpolant_interpolates A.selectedPastPoint A.tensorInterpolationData
    A.linearIndependent_selectedPastPoint

/-- The derived tensor `Tc` minimizes the full coordinate Frobenius norm over the feasible
tensors for the selected-point interpolation problem. -/
theorem Tc_isMinOn_feasibleSet (A : TensorMethodTransition n p) :
    IsMinOn (fun T ↦ T.fullFrobeniusNorm)
      (ThirdOrderTensor.interpolationFeasibleSet A.selectedPastPoint A.tensorInterpolationData) A.Tc := by
  simpa [Tc] using
    ThirdOrderTensor.gramInterpolant_isMinOn A.selectedPastPoint A.tensorInterpolationData
      A.linearIndependent_selectedPastPoint

/-- The derived tensor `Vc` lies in the symmetric quartic interpolation feasible set attached to
the selected points. -/
theorem Vc_mem_feasibleSet (A : TensorMethodTransition n p) :
    A.Vc ∈ Tensor4.Quartic.feasibleSet A.selectedPastPoint A.quarticInterpolationData := by
  simpa [Vc] using
    Tensor4.Quartic.interpolant_mem A.selectedPastPoint
      A.quarticInterpolationData A.linearIndependent_selectedPastPoint

/-- The derived tensor `Vc` is a least-norm feasible tensor for the quartic interpolation
problem. -/
theorem Vc_isMinOn_feasibleSet (A : TensorMethodTransition n p) :
    IsMinOn (fun V ↦ V.frobeniusNorm)
      (Tensor4.Quartic.feasibleSet A.selectedPastPoint A.quarticInterpolationData) A.Vc := by
  simpa [Vc] using
    Tensor4.Quartic.interpolant_isMinOn A.selectedPastPoint
      A.quarticInterpolationData A.linearIndependent_selectedPastPoint

/-- Step `6` records a feasible trial step for the canonical quadratic trust-region subproblem. -/
theorem quadraticStep_mem_feasibleSet (A : TensorMethodTransition n p) :
    A.dN ∈ A.quadraticSubproblem.feasibleSet :=
  A.quadraticStep_feasible

/-- The Step `6` trial step satisfies the current trust-region bound from the canonical quadratic
subproblem. -/
theorem norm_dN_le_radius (A : TensorMethodTransition n p) :
    ‖A.dN‖ ≤ A.quadraticSubproblem.radius :=
  (TrustRegionSubproblem.mem_feasibleSet_iff A.quadraticSubproblem A.dN).1
    A.quadraticStep_feasible

/-- The tensor-model trial point from Step `5` is `xc + dT`. -/
def tensorTrialPoint (A : TensorMethodTransition n p) : Point :=
  A.xc + A.dT

/-- The quadratic-model trial point from Step `6` is `xc + dN`. -/
def quadraticTrialPoint (A : TensorMethodTransition n p) : Point :=
  A.xc + A.dN

/-- The Step `6` quadratic-model trial point lies in the translated trust region centered at the
current iterate `xc`. -/
theorem quadraticTrialPoint_mem_closedBall (A : TensorMethodTransition n p) :
    A.quadraticTrialPoint ∈ Metric.closedBall A.xc A.quadraticSubproblem.radius := by
  simpa [quadraticTrialPoint] using
    (TrustRegionSubproblem.center_add_mem_closedBall_iff
      A.quadraticSubproblem A.xc A.dN).2 A.quadraticStep_feasible

/-- Step `7` prefers the tensor-model trial data exactly when its trial value is no larger than
the quadratic-model trial value. -/
def tensorPreferred (A : TensorMethodTransition n p) : Prop :=
  A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint

/-- Step `7` chooses the next iterate by comparing the tensor-model and quadratic-model trial
objective values. -/
def xNext (A : TensorMethodTransition n p) : Point :=
  minOn A.f A.tensorTrialPoint A.quadraticTrialPoint

/-- Step `7` updates the next trust-region radius in parallel with the chosen trial point. -/
def ΔNext (A : TensorMethodTransition n p) : ℝ :=
  if A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint then
    A.ΔT
  else
    A.ΔN

/-- Step `8` records the objective value at the chosen next iterate. -/
def fNext (A : TensorMethodTransition n p) : ℝ :=
  A.f A.xNext

/-- Expanding `tensorPreferred` gives the Step `7` trial-value comparison. -/
theorem tensorPreferred_iff (A : TensorMethodTransition n p) :
    A.tensorPreferred ↔ A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint :=
  Iff.rfl

/-- Step `7` updates the next iterate by comparing the tensor-model and quadratic-model trial
objective values. -/
theorem xNext_eq_choose (A : TensorMethodTransition n p) :
    A.xNext =
      if A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint then
        A.tensorTrialPoint
      else
        A.quadraticTrialPoint := by
  split
  · exact minOn_eq_left ‹_›
  · exact minOn_eq_right ‹_›

/-- Step `7` updates the next trust-region radius in parallel with the chosen trial point. -/
theorem ΔNext_eq_choose (A : TensorMethodTransition n p) :
    A.ΔNext =
      if A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint then
        A.ΔT
      else
        A.ΔN :=
  rfl

/-- If the tensor-model trial value is no larger than the quadratic-model trial value, then Step
`7` keeps the tensor-model trial point. -/
theorem xNext_eq_tensorTrialPoint (A : TensorMethodTransition n p) (h : A.tensorPreferred) :
    A.xNext = A.tensorTrialPoint := by
  exact minOn_eq_left h

/-- If the tensor-model trial value is larger than the quadratic-model trial value, then Step `7`
keeps the quadratic-model trial point. -/
theorem xNext_eq_quadraticTrialPoint (A : TensorMethodTransition n p) (h : ¬A.tensorPreferred) :
    A.xNext = A.quadraticTrialPoint := by
  exact minOn_eq_right h

/-- If the tensor-model trial value is no larger than the quadratic-model trial value, then Step
`7` keeps the tensor-model trust-region radius. -/
theorem ΔNext_eq_tensorRadius (A : TensorMethodTransition n p) (h : A.tensorPreferred) :
    A.ΔNext = A.ΔT := by
  by_cases hchoose : A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint
  · simp [ΔNext, hchoose]
  · exact False.elim (hchoose h)

/-- If the tensor-model trial value is larger than the quadratic-model trial value, then Step `7`
keeps the quadratic-model trust-region radius. -/
theorem ΔNext_eq_quadraticRadius (A : TensorMethodTransition n p) (h : ¬A.tensorPreferred) :
    A.ΔNext = A.ΔN := by
  by_cases hchoose : A.f A.tensorTrialPoint ≤ A.f A.quadraticTrialPoint
  · exact False.elim (h hchoose)
  · simp [ΔNext, hchoose]

/-- Step `8` records the objective value at the chosen next iterate. -/
theorem fNext_eq_value (A : TensorMethodTransition n p) :
    A.fNext = A.f A.xNext := rfl

end TensorMethodTransition

end

end
