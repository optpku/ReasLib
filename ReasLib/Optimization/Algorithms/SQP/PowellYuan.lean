/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.MeritBacktracking
public import ReasLib.Optimization.LineSearch.Watchdog
public import ReasLib.Optimization.Problems.WilsonHanPowell
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Powell–Yuan SQP method

A recorded Powell–Yuan run uses a solution of the Wilson–Han–Powell quadratic
subproblem as its search direction. If the direction norm exceeds the tolerance,
the merit line search determines the accepted step length and penalty parameter.
The run advances to the accepted trial point, carries the penalty forward, and
updates its Hessian approximation.

The smooth exact-penalty specialization treats equality constraints. A direction
is feasible in the subproblem exactly when it solves the linearized constraint
equation `A(x_k)ᵀ d = -c(x_k)`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 12.
-/

@[expose] public section

noncomputable section

variable {n me mi m : ℕ}

/-- The Powell–Yuan trial point from iterate `x` uses direction `d` and steplength `β`. -/
abbrev powellYuanTrialPoint
    (x d : EuclideanSpace ℝ (Fin n)) (β : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Watchdog.trialPoint x d β

/-- The Powell–Yuan trial point is `x + β • d`. -/
theorem powellYuanTrialPoint_eq
    (x d : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    powellYuanTrialPoint x d β = x + β • d :=
  Watchdog.trialPoint_eq x d β

/-- The Powell–Yuan stage update sets the next iterate to the trial point at the accepted
steplength, carries the accepted penalty parameter to the next stage, and relates the two
successive Hessian approximations by the supplied update rule. -/
def powellYuanStepUpdate
    (iterate searchDirection : ℕ → EuclideanSpace ℝ (Fin n))
    (beta : ℕ → ℕ → ℝ)
    (acceptedInnerIndex : ℕ → ℕ)
    (sigmaStart : ℕ → ℝ)
    (sigma : ℕ → ℕ → ℝ)
    (hessianApproximation : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hessianUpdateRule : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop)
    (k : ℕ) : Prop :=
  iterate (k + 1) =
      powellYuanTrialPoint
        (iterate k)
        (searchDirection k)
        (beta k (acceptedInnerIndex k)) ∧
    sigmaStart (k + 1) = sigma k (acceptedInnerIndex k) ∧
    hessianUpdateRule k (hessianApproximation k) (hessianApproximation (k + 1))

/-- The Powell–Yuan stage update is equivalent to the accepted trial-point equation, the
penalty carry-over equation, and the relation between successive Hessian approximations. -/
theorem powellYuanStepUpdate_iff
    (iterate searchDirection : ℕ → EuclideanSpace ℝ (Fin n))
    (beta : ℕ → ℕ → ℝ)
    (acceptedInnerIndex : ℕ → ℕ)
    (sigmaStart : ℕ → ℝ)
    (sigma : ℕ → ℕ → ℝ)
    (hessianApproximation : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hessianUpdateRule : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop)
    (k : ℕ) :
    powellYuanStepUpdate
        iterate
        searchDirection
        beta
        acceptedInnerIndex
        sigmaStart
        sigma
        hessianApproximation
        hessianUpdateRule
        k ↔
      iterate (k + 1) =
          powellYuanTrialPoint
            (iterate k)
            (searchDirection k)
            (beta k (acceptedInnerIndex k)) ∧
        sigmaStart (k + 1) = sigma k (acceptedInnerIndex k) ∧
        hessianUpdateRule k (hessianApproximation k) (hessianApproximation (k + 1)) :=
  Iff.rfl

/-- A recorded Powell–Yuan SQP run starts with an iterate in `ℝ^n`, a positive penalty
parameter, a Hessian approximation, and a nonnegative tolerance `ε`. Its line-search
parameters satisfy `β₁ ∈ (0, 1)`, `β₂ ∈ (β₁, 1)`, and `μ ∈ (0, 1/2)`. At each stage `k ≥ 1`,
the recorded direction globally minimizes the Wilson–Han–Powell quadratic subproblem over
its feasible set, with `me` equality rows and `mi` inequality rows. The run either meets the
stopping test `‖d_k‖ ≤ ε` or records an admissible merit backtracking prefix, moves to the
accepted trial point, carries the accepted penalty to the next stage, and updates the Hessian
approximation by the supplied rule. -/
structure PowellYuanMethod (n me mi : ℕ) where
  beta₁ : ℝ
  beta₂ : ℝ
  μ : ℝ
  tolerance : ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialSigma : ℝ
  initialHessianApproximation : Matrix (Fin n) (Fin n) ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  searchDirection : ℕ → EuclideanSpace ℝ (Fin n)
  acceptedInnerIndex : ℕ → ℕ
  beta : ℕ → ℕ → ℝ
  sigmaStart : ℕ → ℝ
  sigma : ℕ → ℕ → ℝ
  phi : ℕ → ℕ → ℝ → ℝ
  phiDerivAtZero : ℕ → ℕ → ℝ
  phiHasDerivAtZero : ∀ k i : ℕ, HasDerivAt (phi k i) (phiDerivAtZero k i) 0
  sqpSubproblem : ℕ → ReasLib.Optimization.WilsonHanPowellSubproblem n me mi
  sigmaCondition : ℕ → ℕ → ℝ → Prop
  hessianApproximation : ℕ → Matrix (Fin n) (Fin n) ℝ
  hessianUpdateRule :
    ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop
  beta₁_mem : beta₁ ∈ Set.Ioo (0 : ℝ) 1
  beta₂_mem : beta₂ ∈ Set.Ioo beta₁ 1
  mu_mem : μ ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ))
  initialSigma_pos : 0 < initialSigma
  tolerance_nonneg : 0 ≤ tolerance
  iterate_one : iterate 1 = initialPoint
  sigmaStart_one : sigmaStart 1 = initialSigma
  hessianApproximation_one : hessianApproximation 1 = initialHessianApproximation
  direction_solution :
    ∀ k : ℕ, 1 ≤ k →
      (sqpSubproblem k).IsSolution (searchDirection k).ofLp
  stop_or_step :
    ∀ k : ℕ, 1 ≤ k →
      ‖searchDirection k‖ ≤ tolerance ∨
        LineSearch.IsAcceptedMeritBacktracking
            beta₁
            beta₂
            μ
            (phi k)
            (phiDerivAtZero k)
            (sigmaCondition k)
            (beta k)
            (sigma k)
            (acceptedInnerIndex k) ∧
          powellYuanStepUpdate
            iterate
            searchDirection
            beta
            acceptedInnerIndex
            sigmaStart
            sigma
            hessianApproximation
            hessianUpdateRule
            k

namespace PowellYuanMethod

/-- The recorded accepted steplength at stage `k` is `βₖ,i` at the accepted inner-loop
index `i = method.acceptedInnerIndex k`. -/
def stepSizeAt
    (method : PowellYuanMethod n me mi) (k : ℕ) : ℝ :=
  method.beta k (method.acceptedInnerIndex k)

/-- Unfolding `method.stepSizeAt k` gives the accepted trial steplength `βₖ,i`. -/
theorem stepSizeAt_eq
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.stepSizeAt k = method.beta k (method.acceptedInnerIndex k) :=
  rfl

/-- The recorded accepted penalty parameter at stage `k` is `σₖ,i` at the accepted
inner-loop index `i = method.acceptedInnerIndex k`. -/
def acceptedPenaltyParameter
    (method : PowellYuanMethod n me mi) (k : ℕ) : ℝ :=
  method.sigma k (method.acceptedInnerIndex k)

/-- Unfolding `method.acceptedPenaltyParameter k` gives the accepted penalty parameter
`σₖ,i`. -/
theorem acceptedPenaltyParameter_eq
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.acceptedPenaltyParameter k = method.sigma k (method.acceptedInnerIndex k) :=
  rfl

/-- The recorded Hessian approximation `B_k` viewed as a continuous linear self-map of
`ℝ^n`. -/
def hessianOperator
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (method.hessianApproximation k)

/-- Unfolding `method.hessianOperator k` converts the recorded Hessian matrix `B_k` to its
continuous-linear-map action on `ℝ^n`. -/
theorem hessianOperator_eq
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.hessianOperator k =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (method.hessianApproximation k) :=
  rfl

/-- The stopping test at stage `k` compares the direction norm with the tolerance. -/
def terminatedAt
    (method : PowellYuanMethod n me mi) (k : ℕ) : Prop :=
  ‖method.searchDirection k‖ ≤ method.tolerance

/-- A stage meets the stopping test exactly when `‖d_k‖ ≤ ε`. -/
theorem terminatedAt_iff
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.terminatedAt k ↔ ‖method.searchDirection k‖ ≤ method.tolerance :=
  Iff.rfl

/-- The recorded scalar `Φₖ,i'(0)` is the derivative of the recorded merit model `Φₖ,i` at
`0`. -/
theorem phiHasDerivAtZero_at
    (method : PowellYuanMethod n me mi) (k i : ℕ) :
    HasDerivAt (method.phi k i) (method.phiDerivAtZero k i) 0 :=
  method.phiHasDerivAtZero k i

/-- The recorded scalar `Φₖ,i'(0)` agrees with `deriv (Φₖ,i) 0`. -/
theorem phiDerivAtZero_eq_deriv
    (method : PowellYuanMethod n me mi) (k i : ℕ) :
    method.phiDerivAtZero k i = deriv (method.phi k i) 0 := by
  simpa using (method.phiHasDerivAtZero_at k i).deriv.symm

/-- The recorded profiles, slopes, penalty data, and steplengths at stage `k` form a merit
backtracking prefix ending at the recorded accepted index. -/
def acceptedInnerLoopAt
    (method : PowellYuanMethod n me mi) (k : ℕ) : Prop :=
  LineSearch.IsAcceptedMeritBacktracking
    method.beta₁
    method.beta₂
    method.μ
    (method.phi k)
    (method.phiDerivAtZero k)
    (method.sigmaCondition k)
    (method.beta k)
    (method.sigma k)
    (method.acceptedInnerIndex k)

/-- Stage acceptance is the merit backtracking predicate on the data recorded at that stage. -/
theorem acceptedInnerLoopAt_iff
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.acceptedInnerLoopAt k ↔
      LineSearch.IsAcceptedMeritBacktracking
        method.beta₁
        method.beta₂
        method.μ
        (method.phi k)
        (method.phiDerivAtZero k)
        (method.sigmaCondition k)
        (method.beta k)
        (method.sigma k)
        (method.acceptedInnerIndex k) :=
  Iff.rfl

/-- At every stage `k ≥ 1`, the coordinate vector of the recorded direction is feasible and
globally minimizes the recorded quadratic subproblem over its feasible set. -/
theorem direction_solution_at
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k) :
    (method.sqpSubproblem k).IsSolution (method.searchDirection k).ofLp :=
  method.direction_solution k hk

/-- At each stage `k ≥ 1` that fails the stopping test, the recorded trials form an
accepted merit backtracking prefix. -/
theorem acceptedInnerLoopAt_of_not_terminated
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.acceptedInnerLoopAt k := by
  rcases method.stop_or_step k hk with hStop | hStep
  · exact (hNotTerminated hStop).elim
  · exact hStep.1

/-- If stage `k ≥ 1` does not terminate, then the merit backtracking prefix starts from `βₖ,0 = 1`. -/
theorem beta_zero_at
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.beta k 0 = 1 :=
  (method.acceptedInnerLoopAt_of_not_terminated hk hNotTerminated).1

/-- At each stage `k ≥ 1` that fails the stopping test, the penalty parameter at the
accepted trial index satisfies the recorded admissibility condition. -/
theorem acceptedSigmaCondition_at
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.sigmaCondition k
      (method.acceptedInnerIndex k)
      (method.sigma k (method.acceptedInnerIndex k)) :=
  (method.acceptedInnerLoopAt_of_not_terminated hk hNotTerminated).2.1

/-- At each stage `k ≥ 1` that fails the stopping test, the accepted steplength satisfies
the sufficient-decrease bound for its recorded merit profile and slope. -/
theorem sufficientDecrease_at
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    goldsteinSufficientDecrease
      (method.phi k (method.acceptedInnerIndex k))
      (method.phiDerivAtZero k (method.acceptedInnerIndex k))
      method.μ
      (method.stepSizeAt k) := by
  simpa [PowellYuanMethod.stepSizeAt] using
    (method.acceptedInnerLoopAt_of_not_terminated hk hNotTerminated).2.2.1

/-- At each stage `k ≥ 1` that fails the stopping test, every earlier trial has an
admissible penalty parameter and fails the sufficient-decrease test for its own merit profile. -/
theorem rejectedBeforeAccepted_at
    (method : PowellYuanMethod n me mi) {k j : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) (hj : j < method.acceptedInnerIndex k) :
    method.sigmaCondition k j (method.sigma k j) ∧
      ¬ goldsteinSufficientDecrease
        (method.phi k j)
        (method.phiDerivAtZero k j)
        method.μ
        (method.beta k j) :=
  (method.acceptedInnerLoopAt_of_not_terminated hk hNotTerminated).2.2.2.1 j hj

/-- If stage `k ≥ 1` does not terminate, then every earlier trial steplength is updated
inside the backtracking interval `[β₁ * βₖ,j, β₂ * βₖ,j]`. -/
theorem backtrackingInterval_at
    (method : PowellYuanMethod n me mi) {k j : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) (hj : j < method.acceptedInnerIndex k) :
    LineSearch.backtrackingInterval
      method.beta₁
      method.beta₂
      (method.beta k j)
      (method.beta k (j + 1)) :=
  (method.acceptedInnerLoopAt_of_not_terminated hk hNotTerminated).2.2.2.2 j hj

/-- The recorded data at stage `k` satisfy the Powell–Yuan trial-point, penalty carry-over,
and Hessian update rules. -/
def stepUpdateAt
    (method : PowellYuanMethod n me mi) (k : ℕ) : Prop :=
  powellYuanStepUpdate
    method.iterate
    method.searchDirection
    method.beta
    method.acceptedInnerIndex
    method.sigmaStart
    method.sigma
    method.hessianApproximation
    method.hessianUpdateRule
    k

/-- The stage update predicate is the Powell–Yuan update relation on the recorded sequences. -/
theorem stepUpdateAt_iff
    (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.stepUpdateAt k ↔
      powellYuanStepUpdate
        method.iterate
        method.searchDirection
        method.beta
        method.acceptedInnerIndex
        method.sigmaStart
        method.sigma
        method.hessianApproximation
        method.hessianUpdateRule
        k :=
  Iff.rfl

/-- At each stage `k ≥ 1` that fails the stopping test, the accepted trial determines the
next iterate and carry-over penalty, and the two Hessian approximations satisfy the update rule. -/
theorem stepUpdateAt_of_not_terminated
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.stepUpdateAt k := by
  rcases method.stop_or_step k hk with hStop | hStep
  · exact (hNotTerminated hStop).elim
  · exact hStep.2

/-- At each stage `k ≥ 1` that fails the stopping test, the next iterate is
`x_(k + 1) = x_k + βₖ,i d_k` at the accepted steplength `βₖ,i`. -/
theorem iterate_succ_eq_trialPoint
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.iterate (k + 1) =
      powellYuanTrialPoint
        (method.iterate k)
        (method.searchDirection k)
        (method.stepSizeAt k) := by
  simpa [PowellYuanMethod.stepSizeAt] using
    (method.stepUpdateAt_of_not_terminated hk hNotTerminated).1

/-- At each stage `k ≥ 1` that fails the stopping test, the next stage starts with the
accepted penalty parameter, `σ_(k + 1),-1 = σₖ,i`. -/
theorem sigmaStart_succ_eq_sigma
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.sigmaStart (k + 1) =
      method.sigma k (method.acceptedInnerIndex k) :=
  (method.stepUpdateAt_of_not_terminated hk hNotTerminated).2.1

/-- At each stage `k ≥ 1` that fails the stopping test, the recorded Hessian update rule
relates `B_k` and `B_(k + 1)`. -/
theorem hessianApproximation_succ_spec
    (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    method.hessianUpdateRule
      k
      (method.hessianApproximation k)
      (method.hessianApproximation (k + 1)) :=
  (method.stepUpdateAt_of_not_terminated hk hNotTerminated).2.2

end PowellYuanMethod

/-- A smooth exact-penalty Powell–Yuan run has only equality constraints. It records
the stagewise constraint values `c(x_k)` and Jacobian maps `A(x)`, with feasibility of
a direction `d` in the recorded subproblem equivalent to `A(x_k)ᵀ d = -c(x_k)`. -/
structure SmoothExactPenaltyMethod (n m : ℕ)
    extends PowellYuanMethod n m 0 where
  constraintValue : ℕ → EuclideanSpace ℝ (Fin m)
  constraintJacobian :
    EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)
  sqpSubproblem_mem_iff :
    ∀ k : ℕ, ∀ d : EuclideanSpace ℝ (Fin n),
      d.ofLp ∈ (sqpSubproblem k).feasibleSet ↔
        ContinuousLinearMap.adjoint (constraintJacobian (iterate k)) d = -constraintValue k

namespace SmoothExactPenaltyMethod

/-- A Euclidean direction is feasible at stage `k` when its coordinate vector lies in
the feasible set of the recorded equality-constrained SQP subproblem. -/
def stageFeasible
    (method : SmoothExactPenaltyMethod n m) (k : ℕ)
    (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  d.ofLp ∈ (method.sqpSubproblem k).feasibleSet

/-- Stage feasibility is equivalent to the linearized equality system `A(x_k)ᵀ d = -c(x_k)`. -/
theorem stageFeasible_iff
    (method : SmoothExactPenaltyMethod n m) (k : ℕ)
    (d : EuclideanSpace ℝ (Fin n)) :
    method.stageFeasible k d ↔
      ContinuousLinearMap.adjoint (method.constraintJacobian (method.iterate k)) d =
        -method.constraintValue k :=
  method.sqpSubproblem_mem_iff k d

end SmoothExactPenaltyMethod
