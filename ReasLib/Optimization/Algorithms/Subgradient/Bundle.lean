/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Optimization.LineSearch.NormSquared

/-!
# A bundle subgradient method with serious and null steps

The method chooses nonnegative bundle weights that sum to one, meet a bound on
the weighted linearization error, and minimize the norm of the weighted
subgradient. The search direction is the negative of that subgradient.

A serious step gives sufficient decrease, moves to the trial point, and adjusts
the old linearization errors. A null step keeps the current iterate and the old
errors while adding the trial subgradient with its linearization gap. The
iterates stay fixed after the direction norm meets the stopping tolerance.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BundleMethod

variable {n : ℕ}

/-- The weighted subgradient is the unnormalized sum `∑ i, λ i • g_(i + 1)` over
the bundle elements `1, …, k`. -/
def weightedSubgradient
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (lam : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin k, lam i • g (i.1 + 1)

/-- The weighted subgradient expands to the finite sum `∑ i, λ i • g_(i + 1)`. -/
theorem weightedSubgradient_eq_sum
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (lam : Fin k → ℝ) :
    weightedSubgradient g lam = ∑ i : Fin k, lam i • g (i.1 + 1) :=
  rfl

/-- At stage `k`, feasible bundle weights sum to one, are nonnegative, and have
weighted linearization error `∑ i, λ i * t_i^(k) ≤ ε`. -/
def WeightFeasible
    (t : (k : ℕ) → Fin k → ℝ) (epsilon : ℝ) (k : ℕ) (lam : Fin k → ℝ) : Prop :=
  (∑ i : Fin k, lam i) = 1 ∧
    (∀ i : Fin k, 0 ≤ lam i) ∧
      (∑ i : Fin k, lam i * t k i) ≤ epsilon

/-- Bundle weights are feasible exactly when they satisfy the unit-sum, nonnegativity,
and weighted linearization-error constraints. -/
theorem weightFeasible_iff
    (t : (k : ℕ) → Fin k → ℝ) (epsilon : ℝ) (k : ℕ) (lam : Fin k → ℝ) :
    WeightFeasible t epsilon k lam ↔
      (∑ i : Fin k, lam i) = 1 ∧
        (∀ i : Fin k, 0 ≤ lam i) ∧
          (∑ i : Fin k, lam i * t k i) ≤ epsilon := by
  rfl

/-- The bundle search direction is the negative of the weighted subgradient. -/
def directionFromWeights
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (lam : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  -weightedSubgradient g lam

/-- The direction determined by the bundle weights equals the negated weighted subgradient. -/
theorem directionFromWeights_eq
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (lam : Fin k → ℝ) :
    directionFromWeights g lam = -weightedSubgradient g lam :=
  rfl

/-- A bundle weight solution consists of feasible weights minimizing the norm of the weighted
subgradient and a direction equal to the negative of that weighted subgradient. -/
def IsWeightSolution
    (g : ℕ → EuclideanSpace ℝ (Fin n))
    (t : (k : ℕ) → Fin k → ℝ)
    (epsilon : ℝ)
    (k : ℕ)
    (lam : Fin k → ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  WeightFeasible t epsilon k lam ∧
    (∀ μ : Fin k → ℝ,
      WeightFeasible t epsilon k μ →
        ‖weightedSubgradient g lam‖ ≤ ‖weightedSubgradient g μ‖) ∧
    d = directionFromWeights g lam

/-- The weight solution predicate is equivalent to feasibility, norm comparison with every
feasible weight vector, and the direction equation. -/
theorem isWeightSolution_iff
    (g : ℕ → EuclideanSpace ℝ (Fin n))
    (t : (k : ℕ) → Fin k → ℝ)
    (epsilon : ℝ)
    (k : ℕ)
    (lam : Fin k → ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    IsWeightSolution g t epsilon k lam d ↔
      WeightFeasible t epsilon k lam ∧
        (∀ μ : Fin k → ℝ,
          WeightFeasible t epsilon k μ →
            ‖weightedSubgradient g lam‖ ≤ ‖weightedSubgradient g μ‖) ∧
        d = directionFromWeights g lam :=
  Iff.rfl

/-- The null-step test is the linearization inequality `f y - α * ⟪g, d⟫ ≥ f x - ε`. -/
def SatisfiesNullStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y g d : EuclideanSpace ℝ (Fin n)) (α epsilon : ℝ) : Prop :=
  f y - α * inner ℝ g d ≥ f x - epsilon

/-- The null-step test holds exactly when `f y - α * ⟪g, d⟫ ≥ f x - ε`. -/
theorem satisfiesNullStep_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y g d : EuclideanSpace ℝ (Fin n)) (α epsilon : ℝ) :
    SatisfiesNullStep f x y g d α epsilon ↔
      f y - α * inner ℝ g d ≥ f x - epsilon :=
  Iff.rfl

/-- An accepting trial vector `g` belongs to the subdifferential of `f` at `y` and satisfies
the inner-product bound `⟪g, d⟫ ≥ -(m₁ * ‖d‖ ^ 2)`. -/
def IsAcceptingSubgradient
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y g d : EuclideanSpace ℝ (Fin n)) (m1 : ℝ) : Prop :=
  g ∈ innerProductSubdifferentialAt f y ∧ SatisfiesConjugateSubgradientAcceptanceTest g d m1

/-- Trial-vector acceptance is equivalent to subdifferential membership at the trial point
and the inner-product acceptance test in the recorded direction. -/
theorem isAcceptingSubgradient_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y g d : EuclideanSpace ℝ (Fin n)) (m1 : ℝ) :
    IsAcceptingSubgradient f y g d m1 ↔
      g ∈ innerProductSubdifferentialAt f y ∧ SatisfiesConjugateSubgradientAcceptanceTest g d m1 :=
  Iff.rfl

/-- An admissible bundle trial point satisfies `y = x + α • d` and either sufficient descent
or the null-step linearization inequality for the recorded trial subgradient. -/
def IsTrialStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y g d : EuclideanSpace ℝ (Fin n))
    (α m2 epsilon : ℝ) : Prop :=
  y = x + α • d ∧
    (SatisfiesSufficientDescentStep f x y d α m2 ∨
      SatisfiesNullStep f x y g d α epsilon)

/-- Bundle trial admissibility is equivalent to the trial-point equation together with the
disjunction of sufficient descent and the null-step linearization inequality. -/
theorem isTrialStep_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y g d : EuclideanSpace ℝ (Fin n))
    (α m2 epsilon : ℝ) :
    IsTrialStep f x y g d α m2 epsilon ↔
      y = x + α • d ∧
        (SatisfiesSufficientDescentStep f x y d α m2 ∨
          SatisfiesNullStep f x y g d α epsilon) :=
  Iff.rfl

end BundleMethod

/-- A one-based bundle subgradient run on real Euclidean space records iterates, subgradients,
trial points and step sizes, weights, directions, and linearization errors. It initializes
`x₁` at the initial point with subgradient `g₁` and error `1`, and imposes
`0 < m₂ < m₁ < 1 / 2`, `0 < ε`, and `0 < η`. At every positive stage the weights solve
the constrained minimum-norm subproblem. At a continuing stage the trial point is admissible
and its recorded subgradient satisfies the acceptance bound. Sufficient descent moves the
iterate to the trial point, adjusts the old errors by the objective change and directional
linearization, and sets the new error to `1`. Otherwise the iterate and old errors stay fixed
and the new error is the linearization gap at the trial point. The iterates stay constant
after a positive stage whose direction has norm at most `η`. -/
structure BundleMethod (n : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  subgradient : ℕ → EuclideanSpace ℝ (Fin n)
  trialPoint : ℕ → EuclideanSpace ℝ (Fin n)
  trialStepSize : ℕ → ℝ
  bundleWeight : (k : ℕ) → Fin k → ℝ
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  linearizationError : (k : ℕ) → Fin k → ℝ
  m1 : ℝ
  m2 : ℝ
  epsilon : ℝ
  eta : ℝ
  m2_pos : 0 < m2
  m2_lt_m1 : m2 < m1
  m1_lt_half : m1 < (1 / 2 : ℝ)
  epsilon_pos : 0 < epsilon
  eta_pos : 0 < eta
  iterate_one : iterate 1 = initialPoint
  subgradient_one_mem : subgradient 1 ∈ innerProductSubdifferentialAt objective initialPoint
  linearizationError_one : linearizationError 1 (0 : Fin 1) = 1
  stepTwoSpec (k : ℕ) (hk : 1 ≤ k) :
    BundleMethod.IsWeightSolution
      subgradient
      linearizationError
      epsilon
      k
      (bundleWeight k)
      (direction k)
  trialStepSpec (k : ℕ) (hk : 1 ≤ k) (hcont : eta < ‖direction k‖) :
    BundleMethod.IsTrialStep
      objective
      (iterate k)
      (trialPoint k)
      (subgradient (k + 1))
      (direction k)
      (trialStepSize k)
      m2
      epsilon
  trialSubgradientSpec (k : ℕ) (hk : 1 ≤ k) (hcont : eta < ‖direction k‖) :
    BundleMethod.IsAcceptingSubgradient
      objective
      (trialPoint k)
      (subgradient (k + 1))
      (direction k)
      m1
  iterate_succ_of_serious
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hserious :
        SatisfiesSufficientDescentStep
          objective
          (iterate k)
          (trialPoint k)
          (direction k)
          (trialStepSize k)
          m2) :
    iterate (k + 1) = trialPoint k
  linearizationError_succ_of_serious_old
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hserious :
        SatisfiesSufficientDescentStep
          objective
          (iterate k)
          (trialPoint k)
          (direction k)
          (trialStepSize k)
          m2)
      (i : Fin k) :
    linearizationError (k + 1) (Fin.castSucc i) =
      linearizationError k i +
        objective (iterate (k + 1)) -
          objective (iterate k) -
            trialStepSize k * inner ℝ (subgradient (i.1 + 1)) (direction k)
  linearizationError_succ_of_serious_new
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hserious :
        SatisfiesSufficientDescentStep
          objective
          (iterate k)
          (trialPoint k)
          (direction k)
          (trialStepSize k)
          m2) :
    linearizationError (k + 1) (Fin.last k) = 1
  iterate_succ_of_null
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hnull :
        ¬ SatisfiesSufficientDescentStep
            objective
            (iterate k)
            (trialPoint k)
            (direction k)
            (trialStepSize k)
            m2) :
    iterate (k + 1) = iterate k
  linearizationError_succ_of_null_old
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hnull :
        ¬ SatisfiesSufficientDescentStep
            objective
            (iterate k)
            (trialPoint k)
            (direction k)
            (trialStepSize k)
            m2)
      (i : Fin k) :
    linearizationError (k + 1) (Fin.castSucc i) = linearizationError k i
  linearizationError_succ_of_null_new
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hnull :
        ¬ SatisfiesSufficientDescentStep
            objective
            (iterate k)
            (trialPoint k)
            (direction k)
            (trialStepSize k)
            m2) :
    linearizationError (k + 1) (Fin.last k) =
      objective (iterate k) -
        objective (trialPoint k) +
          trialStepSize k * inner ℝ (subgradient (k + 1)) (direction k)
  iterate_tail_eq_of_stop (k : ℕ) (hk : 1 ≤ k) (hstop : ‖direction k‖ ≤ eta)
      (l : ℕ) (hkl : k ≤ l) :
    iterate (l + 1) = iterate k
namespace BundleMethod

variable {n : ℕ}

/-- The iterate sequence of a bundle run is the function `k ↦ x_k`. -/
def iterateSequence (method : BundleMethod n) : ℕ → EuclideanSpace ℝ (Fin n) :=
  method.iterate

/-- Evaluating the iterate sequence at index `k` returns the recorded iterate `x_k`. -/
theorem iterateSequence_apply (method : BundleMethod n) (k : ℕ) :
    method.iterateSequence k = method.iterate k :=
  rfl

/-- At the initial point `x₁`, the recorded vector `g₁` is a subgradient of
`method.objective`. -/
theorem subgradient_one_mem_at_initialPoint (method : BundleMethod n) :
    method.subgradient 1 ∈ innerProductSubdifferentialAt method.objective method.initialPoint :=
  method.subgradient_one_mem

/-- `method.shiftedIterate k` is the iterate sequence reindexed from stage `1`, i.e.
`x_(k + 1)`. -/
def shiftedIterate (method : BundleMethod n) : ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ method.iterate (k + 1)

/-- The shifted sequence at index `k` is the recorded iterate at stage `k + 1`. -/
theorem shiftedIterate_apply (method : BundleMethod n) (k : ℕ) :
    method.shiftedIterate k = method.iterate (k + 1) :=
  rfl

/-- The method stops at stage `k` when the direction norm satisfies `‖d_k‖ ≤ η`. -/
def stopsAt (method : BundleMethod n) (k : ℕ) : Prop :=
  ‖method.direction k‖ ≤ method.eta

/-- Unfolding `method.stopsAt k` gives the stopping condition `‖d_k‖ ≤ η`. -/
theorem stopsAt_iff (method : BundleMethod n) (k : ℕ) :
    method.stopsAt k ↔ ‖method.direction k‖ ≤ method.eta :=
  Iff.rfl

/-- At a positive stage, the recorded weights and direction solve the constrained
minimum-norm bundle subproblem. -/
theorem weightSolutionAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k) :
    IsWeightSolution
      method.subgradient
      method.linearizationError
      method.epsilon
      k
      (method.bundleWeight k)
      (method.direction k) :=
  method.stepTwoSpec k hk

/-- At a positive stage, the recorded weights are nonnegative, sum to one, and meet the
weighted linearization-error bound. -/
theorem bundleWeightFeasibleAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k) :
    WeightFeasible
      method.linearizationError
      method.epsilon
      k
      (method.bundleWeight k) :=
  (isWeightSolution_iff
      method.subgradient
      method.linearizationError
      method.epsilon
      k
      (method.bundleWeight k)
      (method.direction k)).1 (method.stepTwoSpec k hk) |>.1

/-- If `k ≥ 1`, the recorded bundle weights minimize the norm of the weighted
subgradient combination among all feasible weights. -/
theorem weightedSubgradient_norm_le
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    {μ : Fin k → ℝ}
    (hμ :
      WeightFeasible
        method.linearizationError
        method.epsilon
        k
        μ) :
    ‖weightedSubgradient method.subgradient (method.bundleWeight k)‖ ≤
      ‖weightedSubgradient method.subgradient μ‖ :=
  (isWeightSolution_iff
      method.subgradient
      method.linearizationError
      method.epsilon
      k
      (method.bundleWeight k)
      (method.direction k)).1 (method.stepTwoSpec k hk) |>.2.1 μ hμ

/-- At a positive stage, the recorded direction is the negative of the weighted subgradient. -/
theorem direction_eq_directionFromWeights
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.direction k =
      directionFromWeights method.subgradient (method.bundleWeight k) :=
  (isWeightSolution_iff
      method.subgradient
      method.linearizationError
      method.epsilon
      k
      (method.bundleWeight k)
      (method.direction k)).1 (method.stepTwoSpec k hk) |>.2.2

/-- At a positive continuing stage, the recorded trial point satisfies the trial-point equation
and either sufficient descent or the null-step inequality. -/
theorem trialStepSpecAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖) :
    IsTrialStep
      method.objective
      (method.iterate k)
      (method.trialPoint k)
      (method.subgradient (k + 1))
      (method.direction k)
      (method.trialStepSize k)
      method.m2
      method.epsilon :=
  method.trialStepSpec k hk hcont

/-- If `k ≥ 1` and the stopping test fails, the recorded `g_(k + 1)` is a subgradient of
`method.objective` at the trial point `y_k`. -/
theorem trialSubgradient_memAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖) :
    method.subgradient (k + 1) ∈ innerProductSubdifferentialAt method.objective (method.trialPoint k) :=
  (isAcceptingSubgradient_iff
      method.objective
      (method.trialPoint k)
      (method.subgradient (k + 1))
      (method.direction k)
      method.m1).1 (method.trialSubgradientSpec k hk hcont) |>.1

/-- If `k ≥ 1` and the stopping test fails, the recorded `g_(k + 1)` satisfies the acceptance
inequality `⟪g_(k + 1), d_k⟫ ≥ -(m₁ * ‖d_k‖ ^ 2)`. -/
theorem trialSubgradient_acceptsAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖) :
    SatisfiesConjugateSubgradientAcceptanceTest
      (method.subgradient (k + 1))
      (method.direction k)
      method.m1 :=
  (isAcceptingSubgradient_iff
      method.objective
      (method.trialPoint k)
      (method.subgradient (k + 1))
      (method.direction k)
      method.m1).1 (method.trialSubgradientSpec k hk hcont) |>.2

/-- If `k ≥ 1` and the stopping test fails, the recorded trial point is
`x_k + α_k d_k`. -/
theorem trialPoint_eq_add_smul_direction
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖) :
    method.trialPoint k = method.iterate k + method.trialStepSize k • method.direction k :=
  (isTrialStep_iff
      method.objective
      (method.iterate k)
      (method.trialPoint k)
      (method.subgradient (k + 1))
      (method.direction k)
      (method.trialStepSize k)
      method.m2
      method.epsilon).1 (method.trialStepSpec k hk hcont) |>.1

/-- If `k ≥ 1` and the stopping test fails, the trial point satisfies either sufficient descent
or the null-step linearization inequality. -/
theorem serious_or_nullStepAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖) :
    SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2 ∨
      SatisfiesNullStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.subgradient (k + 1))
        (method.direction k)
        (method.trialStepSize k)
        method.epsilon :=
  (isTrialStep_iff
      method.objective
      (method.iterate k)
      (method.trialPoint k)
      (method.subgradient (k + 1))
      (method.direction k)
      (method.trialStepSize k)
      method.m2
      method.epsilon).1 (method.trialStepSpec k hk hcont) |>.2

/-- If `k ≥ 1`, the stopping test fails, and the serious-step inequality does not hold, then the
trial point and its recorded subgradient satisfy the null-step linearization inequality. -/
theorem nullStepSpecAt
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hnull :
      ¬ SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2) :
    SatisfiesNullStep
      method.objective
      (method.iterate k)
      (method.trialPoint k)
      (method.subgradient (k + 1))
      (method.direction k)
      (method.trialStepSize k)
      method.epsilon := by
  rcases method.serious_or_nullStepAt hk hcont with hserious | hnullStep
  · exact False.elim (hnull hserious)
  · exact hnullStep

/-- If `k ≥ 1`, the stopping test fails, and the serious-step test holds, then the next iterate
is the recorded trial point `y_k`. -/
theorem iterate_succ_eq_trialPoint_of_serious
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hserious :
      SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2) :
    method.iterate (k + 1) = method.trialPoint k :=
  method.iterate_succ_of_serious k hk hcont hserious

/-- If `k ≥ 1`, the stopping test fails, and the serious-step test does not hold, then the next
iterate stays at `x_k`. -/
theorem iterate_succ_eq_self_of_null
    (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hnull :
      ¬ SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2) :
    method.iterate (k + 1) = method.iterate k :=
  method.iterate_succ_of_null k hk hcont hnull

/-- If the stopping test holds at a positive stage `k`, every later iterate equals `x_k`. -/
theorem iterate_eq_of_stop
    (method : BundleMethod n) {k l : ℕ} (hk : 1 ≤ k)
    (hstop : method.stopsAt k) (hkl : k ≤ l) :
    method.iterate (l + 1) = method.iterate k :=
  method.iterate_tail_eq_of_stop k hk hstop l hkl

/-- An iterate is ε-optimal when its objective value is at most the real infimum of the
objective plus the tolerance ε. -/
def isEpsilonOptimalAt (method : BundleMethod n) (k : ℕ) : Prop :=
  method.objective (method.iterate k) ≤ iInf method.objective + method.epsilon

/-- An iterate is ε-optimal exactly when its objective value is at most `iInf f + ε`
for the recorded objective `f` and tolerance ε. -/
theorem isEpsilonOptimalAt_iff
    (method : BundleMethod n) (k : ℕ) :
    method.isEpsilonOptimalAt k ↔
      method.objective (method.iterate k) ≤ iInf method.objective + method.epsilon :=
  Iff.rfl

end BundleMethod
