module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReasLib.Optimization.EqualityConstrained.ReducedGradient

/-!
# Generalized reduced-gradient runs

The stage data record the transposed basic and nonbasic constraint
Jacobians. The basic gradient determines the multiplier equation, and
subtracting the nonbasic multiplier term from the nonbasic gradient gives
the reduced gradient.

A run records the iterates, initial steplengths, and continuation test.
The accepted-step extension records a positive step, a trial point with
small constraint residual and strict objective decrease, and the update
to the next iterate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), as credited at the ReasBook project level.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

variable {basicDim nonbasicDim : ℕ}

/-- `GeneralizedReducedGradientStepTwoSpec objective constraint x A_B A_N λ g̃` states that the
four coordinate slices are differentiable at `x = (x_B, x_N)`; `A_B`, `A_N` are the
transposed constraint Jacobian blocks. The basic partial gradient is the product of
`A_B` and `λ`, and the reduced gradient `g̃` is the nonbasic partial gradient minus
`A_N λ`. -/
structure GeneralizedReducedGradientStepTwoSpec
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : EuclideanSpace ℝ (Fin basicDim))
    (gTilde : EuclideanSpace ℝ (Fin nonbasicDim)) : Prop where
  constraintBasic_hasFDerivAt :
    HasFDerivAt
      (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ constraint (xB, x.2))
      (fderiv ℝ (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ constraint (xB, x.2)) x.1)
      x.1
  constraintNonbasic_hasFDerivAt :
    HasFDerivAt
      (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ constraint (x.1, xN))
      (fderiv ℝ (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ constraint (x.1, xN)) x.2)
      x.2
  objectiveBasic_hasGradientAt :
    HasGradientAt
      (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ objective (xB, x.2))
      (gradient (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ objective (xB, x.2)) x.1)
      x.1
  objectiveNonbasic_hasGradientAt :
    HasGradientAt
      (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ objective (x.1, xN))
      (gradient (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ objective (x.1, xN)) x.2)
      x.2
  basicJacobian_eq :
    AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose
  nonbasicJacobian_eq :
    AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose
  multiplier_eq :
    partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
      Matrix.toEuclideanLin AB lam
  reducedGradient_eq :
    gTilde =
      partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
        Matrix.toEuclideanLin AN lam

/-- The four slice derivative conditions, two transposed constraint Jacobian identities,
multiplier equation, and reduced-gradient equation give the split linearization certificate
at `x`. -/
def GeneralizedReducedGradientStepTwoSpec.ofConditions
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : EuclideanSpace ℝ (Fin basicDim)) (gTilde : EuclideanSpace ℝ (Fin nonbasicDim))
    (h :
      HasFDerivAt
          (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ constraint (xB, x.2))
          (fderiv ℝ (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ constraint (xB, x.2)) x.1)
          x.1 ∧
        HasFDerivAt
          (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ constraint (x.1, xN))
          (fderiv ℝ (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ constraint (x.1, xN)) x.2)
          x.2 ∧
        HasGradientAt
          (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ objective (xB, x.2))
          (gradient (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ objective (xB, x.2)) x.1)
          x.1 ∧
        HasGradientAt
          (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ objective (x.1, xN))
          (gradient (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ objective (x.1, xN)) x.2)
          x.2 ∧
        AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
          Matrix.toEuclideanLin AB lam ∧
        gTilde =
          partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
            Matrix.toEuclideanLin AN lam) :
    GeneralizedReducedGradientStepTwoSpec objective constraint x AB AN lam gTilde := by
  rcases h with ⟨hConstraintBasic, hConstraintNonbasic, hObjectiveBasic, hObjectiveNonbasic,
    hBasicJacobian, hNonbasicJacobian, hMultiplier, hReducedGradient⟩
  exact ⟨
    hConstraintBasic,
    hConstraintNonbasic,
    hObjectiveBasic,
    hObjectiveNonbasic,
    hBasicJacobian,
    hNonbasicJacobian,
    hMultiplier,
    hReducedGradient⟩

/-- Unfolding `GeneralizedReducedGradientStepTwoSpec` gives the four differentiability
hypotheses together with the matrix identities and reduced-gradient formula. -/
theorem generalizedReducedGradientStepTwoSpec_iff
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : EuclideanSpace ℝ (Fin basicDim)) (gTilde : EuclideanSpace ℝ (Fin nonbasicDim)) :
    GeneralizedReducedGradientStepTwoSpec objective constraint x AB AN lam gTilde ↔
      HasFDerivAt
          (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ constraint (xB, x.2))
          (fderiv ℝ (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ constraint (xB, x.2)) x.1)
          x.1 ∧
        HasFDerivAt
          (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ constraint (x.1, xN))
          (fderiv ℝ (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ constraint (x.1, xN)) x.2)
          x.2 ∧
        HasGradientAt
          (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ objective (xB, x.2))
          (gradient (fun xB : EuclideanSpace ℝ (Fin basicDim) ↦ objective (xB, x.2)) x.1)
          x.1 ∧
        HasGradientAt
          (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ objective (x.1, xN))
          (gradient (fun xN : EuclideanSpace ℝ (Fin nonbasicDim) ↦ objective (x.1, xN)) x.2)
          x.2 ∧
        AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
          Matrix.toEuclideanLin AB lam ∧
        gTilde =
          partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
            Matrix.toEuclideanLin AN lam := by
  constructor
  · intro h
    exact ⟨
      h.constraintBasic_hasFDerivAt,
      h.constraintNonbasic_hasFDerivAt,
      h.objectiveBasic_hasGradientAt,
      h.objectiveNonbasic_hasGradientAt,
      h.basicJacobian_eq,
      h.nonbasicJacobian_eq,
      h.multiplier_eq,
      h.reducedGradient_eq⟩
  · exact GeneralizedReducedGradientStepTwoSpec.ofConditions
      objective constraint x AB AN lam gTilde

/-- A generalized reduced-gradient run records the objective, constraint, and feasible set,
the active iterate sequence with its Jacobian, multiplier, and reduced-gradient data,
and the initial trial steplengths and continuation law. -/
structure GeneralizedReducedGradientRun where
  feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ
  constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
    EuclideanSpace ℝ (Fin basicDim)
  ε : ℝ
  active : ℕ → Prop
  iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ
  nonbasicJacobian : ℕ → Matrix (Fin nonbasicDim) (Fin basicDim) ℝ
  multiplier : ℕ → EuclideanSpace ℝ (Fin basicDim)
  reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim)
  initialStepSize : ℕ → ℝ
  iterate_mem_feasibleSet :
    ∀ k, 1 ≤ k → active k → iterate k ∈ feasibleSet
  basicJacobian_nonsingular :
    ∀ k, 1 ≤ k → active k → IsUnit (Matrix.det (basicJacobian k))
  stepTwoSpec :
    ∀ k, 1 ≤ k → active k →
      GeneralizedReducedGradientStepTwoSpec
        objective
        constraint
        (iterate k)
        (basicJacobian k)
        (nonbasicJacobian k)
        (multiplier k)
        (reducedGradient k)
  active_succ_iff :
    ∀ k, (1 ≤ k → active (k + 1)) ↔ active k ∧ ε < ‖reducedGradient k‖

/-- A generalized reduced-gradient run with an accepted trial point and steplength at each
stage. At continuing positive stages, the steplength is positive and the trial point
satisfies the residual bound, strictly decreases the objective, and equals the next iterate. -/
structure GeneralizedReducedGradientAcceptedStepRun extends
    _root_.GeneralizedReducedGradientRun (basicDim := basicDim) (nonbasicDim := nonbasicDim) where
  εBar : ℝ
  acceptedTrialPoint : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
  acceptedTrialStepSize : ℕ → ℝ
  epsilonBar_pos : 0 < εBar
  acceptedTrialStepSize_pos :
    ∀ k, 1 ≤ k → active (k + 1) → 0 < acceptedTrialStepSize k
  acceptedTrialPoint_residual_small :
    ∀ k, 1 ≤ k → active (k + 1) →
      ‖constraint (acceptedTrialPoint k)‖ ≤ εBar
  acceptedTrialPoint_objectiveDecrease :
    ∀ k, 1 ≤ k → active (k + 1) →
      objective (acceptedTrialPoint k) < objective (iterate k)
  iterate_succ_eq_acceptedTrialPoint :
    ∀ k, 1 ≤ k → active (k + 1) → iterate (k + 1) = acceptedTrialPoint k

/-- The stored accepted steplength and trial point of `run` at stage `k`, in that order. -/
def GeneralizedReducedGradientAcceptedStepRun.acceptedStep
    (run : GeneralizedReducedGradientAcceptedStepRun (basicDim := basicDim)
      (nonbasicDim := nonbasicDim)) (k : ℕ) :
    ℝ × (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) :=
  (run.acceptedTrialStepSize k, run.acceptedTrialPoint k)

namespace GeneralizedReducedGradientRun

/-- The inverse blocks `A_B(x_k)⁻¹` are uniformly bounded in Frobenius norm along the active
positive stages. -/
def uniformlyBoundedBasicJacobianInverse
    (run : _root_.GeneralizedReducedGradientRun (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) : Prop :=
  ∃ C ∈ Set.Ici (0 : ℝ),
    ∀ k, 1 ≤ k → run.active k → ‖(run.basicJacobian k)⁻¹‖ ≤ C

/-- The initial trial steplengths have a uniform lower bound: there is a constant `δ₀ > 0` with
`δ₀ * ‖g̃_k‖ ≤ α_k⁽⁰⁾` at every continuing stage. -/
def initialStepSizeLowerBoundByReducedGradient
    (run : _root_.GeneralizedReducedGradientRun (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) : Prop :=
  ∃ δ0 ∈ Set.Ioi (0 : ℝ),
    ∀ k, 1 ≤ k → run.active (k + 1) →
      δ0 * ‖run.reducedGradient k‖ ≤ run.initialStepSize k

/-- The partial sums `∑_{k=1}^N α_k⁽⁰⁾ / ‖g̃_k‖` diverge to `+∞`. -/
def initialStepSizeOverReducedGradientNormPartialSumsDiverge
    (run : _root_.GeneralizedReducedGradientRun (basicDim := basicDim)
    (nonbasicDim := nonbasicDim)) : Prop :=
  Tendsto
    (fun N : ℕ ↦
      Finset.sum (Finset.Icc 1 N) fun k ↦
        run.initialStepSize k / ‖run.reducedGradient k‖)
    atTop
    atTop

end GeneralizedReducedGradientRun
