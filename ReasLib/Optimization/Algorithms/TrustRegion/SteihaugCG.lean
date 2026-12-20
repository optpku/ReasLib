/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Steihaug conjugate-gradient trust-region method

A Steihaug-CG run uses a positive-definite weight matrix for both the
trust-region norm and preconditioning. The run records the conjugate-gradient
updates of the trial step, model gradient, preconditioned gradient, and
search direction. The residual test compares the preconditioned residual
norm with a tolerance times its initial value.

Nonpositive curvature and trial steps that reach or cross the trust-region
boundary both return a point on the weighted sphere. A residual stop
returns the current interior step, or the zero step if the initial test
already succeeds.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- The scalar `xᵀ A x` appearing in the Steihaug-CG recurrences. -/
def matrixQuadratic (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x (A.mulVec x)

/-- The `W`-norm `‖x‖_W = sqrt (xᵀ W x)` used by the Steihaug-CG algorithm. -/
def steihaugWeightedNorm (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (matrixQuadratic W x)

/-- The preconditioned residual pairing `gᵀ v` used by Steihaug-CG. -/
def steihaugResidualPairing (g v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct g v

/-- The preconditioned residual norm `sqrt (gᵀ v)` used in the Steihaug-CG stopping test. -/
def steihaugResidualNorm (g v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (steihaugResidualPairing g v)

/-- The preconditioned residual pairing `g_jᵀ v_j` at iteration `j`. -/
def steihaugResidualPairingAt
    (gradient preconditionedGradient : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  steihaugResidualPairing (gradient j) (preconditionedGradient j)

/-- The residual norm `sqrt (g_jᵀ v_j)` at iteration `j`. -/
def steihaugResidualNormAt
    (gradient preconditionedGradient : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  steihaugResidualNorm (gradient j) (preconditionedGradient j)

/-- The initial Steihaug-CG residual norm `sqrt (g₀ᵀ v₀)`. -/
def steihaugInitialResidualNorm
    (gradient preconditionedGradient : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  steihaugResidualNormAt gradient preconditionedGradient 0

/-- The residual threshold `ε * sqrt (g₀ᵀ v₀)` used by the stopping test. -/
def steihaugResidualThreshold
    (ε : ℝ) (gradient preconditionedGradient : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ε * steihaugInitialResidualNorm gradient preconditionedGradient

/-- A Steihaug-CG trace for a weighted trust-region subproblem with positive tolerance and radius
and a positive definite weight matrix with a two-sided inverse. The trace records initialization,
trial-step and residual recurrences, both boundary exits, the residual stopping tests, and the
returned step. The predicate `activeIteration j` marks a reached iteration, and
`continuingIteration j` marks an iteration that proceeds to a trial step after the curvature test. -/
structure SteihaugCGAlgorithm (n : ℕ) where
  initialGradient : EuclideanSpace ℝ (Fin n)
  hessianApprox : Matrix (Fin n) (Fin n) ℝ
  weightMatrix : Matrix (Fin n) (Fin n) ℝ
  weightMatrixInv : Matrix (Fin n) (Fin n) ℝ
  ε : ℝ
  Δ : ℝ
  step : ℕ → EuclideanSpace ℝ (Fin n)
  gradient : ℕ → EuclideanSpace ℝ (Fin n)
  preconditionedGradient : ℕ → EuclideanSpace ℝ (Fin n)
  searchDirection : ℕ → EuclideanSpace ℝ (Fin n)
  α : ℕ → ℝ
  β : ℕ → ℝ
  τNegCurvature : ℕ → ℝ
  τBoundary : ℕ → ℝ
  returnedStep : EuclideanSpace ℝ (Fin n)
  epsilonPos : 0 < ε
  radiusPos : 0 < Δ
  weightMatrixPosDef : weightMatrix.PosDef
  weightMatrixMulInv : weightMatrix * weightMatrixInv = 1
  weightMatrixInvMul : weightMatrixInv * weightMatrix = 1
  stepZero : step 0 = 0
  gradientZero : gradient 0 = initialGradient
  preconditionedGradientZero :
    preconditionedGradient 0 = weightMatrixInv.mulVec (gradient 0)
  searchDirectionZero : searchDirection 0 = -preconditionedGradient 0
  initialStop :
    steihaugInitialResidualNorm gradient preconditionedGradient <
        steihaugResidualThreshold ε gradient preconditionedGradient →
      returnedStep = step 0
  activeIteration : ℕ → Prop
  continuingIteration : ℕ → Prop
  loopEntry :
    steihaugResidualThreshold ε gradient preconditionedGradient ≤
        steihaugInitialResidualNorm gradient preconditionedGradient →
      activeIteration 0
  continuingIteration_active :
    ∀ j : ℕ, continuingIteration j → activeIteration j
  activeIteration_branch :
    ∀ j : ℕ, activeIteration j →
      matrixQuadratic hessianApprox (searchDirection j) ≤ 0 ∨ continuingIteration j
  negativeCurvatureTauPos :
    ∀ j : ℕ, activeIteration j → matrixQuadratic hessianApprox (searchDirection j) ≤ 0 →
      0 < τNegCurvature j
  negativeCurvatureBoundary :
    ∀ j : ℕ, activeIteration j → matrixQuadratic hessianApprox (searchDirection j) ≤ 0 →
      steihaugWeightedNorm weightMatrix (step j + τNegCurvature j • searchDirection j) = Δ
  negativeCurvatureReturnedStep :
    ∀ j : ℕ, activeIteration j → matrixQuadratic hessianApprox (searchDirection j) ≤ 0 →
      returnedStep = step j + τNegCurvature j • searchDirection j
  continuingCurvaturePos :
    ∀ j : ℕ, continuingIteration j →
      0 < matrixQuadratic hessianApprox (searchDirection j)
  alphaUpdate :
    ∀ j : ℕ, continuingIteration j →
      α j =
        steihaugResidualPairingAt gradient preconditionedGradient j /
          matrixQuadratic hessianApprox (searchDirection j)
  stepUpdate :
    ∀ j : ℕ, continuingIteration j → step (j + 1) = step j + α j • searchDirection j
  boundaryTauPos :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) ≥ Δ →
      0 < τBoundary j
  boundaryOnSphere :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) ≥ Δ →
      steihaugWeightedNorm weightMatrix (step j + τBoundary j • searchDirection j) = Δ
  boundaryReturnedStep :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) ≥ Δ →
      returnedStep = step j + τBoundary j • searchDirection j
  gradientUpdate :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      gradient (j + 1) = gradient j + α j • hessianApprox.mulVec (searchDirection j)
  preconditionedGradientUpdate :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      preconditionedGradient (j + 1) = weightMatrixInv.mulVec (gradient (j + 1))
  residualStop :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      steihaugResidualNormAt gradient preconditionedGradient (j + 1) <
          steihaugResidualThreshold ε gradient preconditionedGradient →
        returnedStep = step (j + 1)
  betaDenominatorNeZero :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      steihaugResidualThreshold ε gradient preconditionedGradient ≤
          steihaugResidualNormAt gradient preconditionedGradient (j + 1) →
      steihaugResidualPairingAt gradient preconditionedGradient j ≠ 0
  betaUpdate :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      steihaugResidualThreshold ε gradient preconditionedGradient ≤
          steihaugResidualNormAt gradient preconditionedGradient (j + 1) →
      β j =
        steihaugResidualPairingAt gradient preconditionedGradient (j + 1) /
          steihaugResidualPairingAt gradient preconditionedGradient j
  searchDirectionUpdate :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      steihaugResidualThreshold ε gradient preconditionedGradient ≤
          steihaugResidualNormAt gradient preconditionedGradient (j + 1) →
      searchDirection (j + 1) = -preconditionedGradient (j + 1) + β j • searchDirection j
  nextIterationActive :
    ∀ j : ℕ, continuingIteration j →
      steihaugWeightedNorm weightMatrix (step (j + 1)) < Δ →
      steihaugResidualThreshold ε gradient preconditionedGradient ≤
          steihaugResidualNormAt gradient preconditionedGradient (j + 1) →
      activeIteration (j + 1)

/-- The preconditioned residual pairing `g_jᵀ v_j` governing the Steihaug-CG residual test and `β`-update. -/
abbrev SteihaugCGAlgorithm.residualPairing (A : SteihaugCGAlgorithm n) (j : ℕ) : ℝ :=
  steihaugResidualPairingAt A.gradient A.preconditionedGradient j

/-- The residual norm `sqrt (g_jᵀ v_j)` at iteration `j`. -/
abbrev SteihaugCGAlgorithm.residualNorm (A : SteihaugCGAlgorithm n) (j : ℕ) : ℝ :=
  steihaugResidualNormAt A.gradient A.preconditionedGradient j

/-- The initial Steihaug-CG residual norm `sqrt (g₀ᵀ v₀)`. -/
abbrev SteihaugCGAlgorithm.initialResidualNorm (A : SteihaugCGAlgorithm n) : ℝ :=
  steihaugInitialResidualNorm A.gradient A.preconditionedGradient

/-- The weighted trust-region norm `‖s‖_W` attached to a Steihaug-CG run. -/
abbrev SteihaugCGAlgorithm.weightedNorm (A : SteihaugCGAlgorithm n) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  steihaugWeightedNorm A.weightMatrix s

/-- The residual threshold `ε * sqrt (g₀ᵀ v₀)` used by the residual stopping test. -/
abbrev SteihaugCGAlgorithm.residualThreshold (A : SteihaugCGAlgorithm n) : ℝ :=
  steihaugResidualThreshold A.ε A.gradient A.preconditionedGradient

/-- On a continuing Steihaug-CG iteration, the next trial step is
`s_(j + 1) = s_j + α_j d_j`. -/
theorem SteihaugCGAlgorithm.step_next_eq (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j) :
    A.step (j + 1) = A.step j + A.α j • A.searchDirection j :=
  A.stepUpdate j hContinue

/-- On a continuing Steihaug-CG iteration that stays inside the trust region, the next gradient is
`g_(j+1) = g_j + α_j B d_j`. -/
theorem SteihaugCGAlgorithm.gradient_next_eq (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j)
    (hInterior : steihaugWeightedNorm A.weightMatrix (A.step (j + 1)) < A.Δ) :
    A.gradient (j + 1) = A.gradient j + A.α j • A.hessianApprox.mulVec (A.searchDirection j) :=
  A.gradientUpdate j hContinue hInterior

/-- On a continuing Steihaug-CG iteration that stays inside the trust region, the next preconditioned
gradient is
`v_(j+1) = W⁻¹ g_(j+1)`. -/
theorem SteihaugCGAlgorithm.preconditionedGradient_next_eq (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j)
    (hInterior : steihaugWeightedNorm A.weightMatrix (A.step (j + 1)) < A.Δ) :
    A.preconditionedGradient (j + 1) = A.weightMatrixInv.mulVec (A.gradient (j + 1)) :=
  A.preconditionedGradientUpdate j hContinue hInterior

/-- On a continuing Steihaug-CG iteration that stays inside the trust region and does not satisfy
the residual stopping test, the next search direction is
`d_(j+1) = -v_(j+1) + β_j d_j`. -/
theorem SteihaugCGAlgorithm.searchDirection_next_eq (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j)
    (hInterior : steihaugWeightedNorm A.weightMatrix (A.step (j + 1)) < A.Δ)
    (hResidual : A.residualThreshold ≤ A.residualNorm (j + 1)) :
    A.searchDirection (j + 1) =
      -A.preconditionedGradient (j + 1) + A.β j • A.searchDirection j :=
  A.searchDirectionUpdate j hContinue hInterior hResidual

/-- The quadratic model `q(s) = f + g₀ᵀ s + (1 / 2) sᵀ B s` attached to a Steihaug-CG run,
with explicit constant term `f`. -/
def SteihaugCGAlgorithm.quadraticModel (A : SteihaugCGAlgorithm n) (f : ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f + dotProduct A.initialGradient s + (1 / 2 : ℝ) * matrixQuadratic A.hessianApprox s

/-- The sequence of trial steps `s_j` stored in a Steihaug-CG trace. -/
def SteihaugCGAlgorithm.trialSteps (A : SteihaugCGAlgorithm n) : ℕ → EuclideanSpace ℝ (Fin n) :=
  A.step

end
