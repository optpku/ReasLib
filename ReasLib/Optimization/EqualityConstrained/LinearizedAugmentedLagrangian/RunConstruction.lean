module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseParameters
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

public section

open scoped InnerProductSpace NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The linear part of the step-model gradient is a
positive-definite endomorphism when the algorithmic coefficients are positive. -/
private noncomputable def deterministicModelOperator
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  beta • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    rho • (EqualityConstrained.constraintGradient c x).comp (fderiv ℝ c x)

/-- Positivity of the proximal coefficient makes the
deterministic model operator continuously invertible. -/
private lemma deterministicModelOperator_isInvertible
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    (deterministicModelOperator c rho beta x).IsInvertible := by
  have hinjective : Function.Injective (deterministicModelOperator c rho beta x) := by
    intro p q hpq
    let v : EuclideanSpace ℝ (Fin n) := p - q
    have hvKernel : deterministicModelOperator c rho beta x v = 0 := by
      dsimp only [v]
      rw [map_sub, hpq, sub_self]
    have hpair :
        inner ℝ (deterministicModelOperator c rho beta x v) v =
          beta * ‖v‖ ^ 2 + rho * ‖fderiv ℝ c x v‖ ^ 2 := by
      simp only [deterministicModelOperator, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        EqualityConstrained.constraintGradient_def]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hsum : beta * ‖v‖ ^ 2 + rho * ‖fderiv ℝ c x v‖ ^ 2 = 0 := by
      rw [← hpair, hvKernel, inner_zero_left]
    have hfirstNonnegative : 0 ≤ beta * ‖v‖ ^ 2 :=
      mul_nonneg hbeta.le (sq_nonneg _)
    have hsecondNonnegative : 0 ≤ rho * ‖fderiv ℝ c x v‖ ^ 2 :=
      mul_nonneg hrho.le (sq_nonneg _)
    have hfirst : beta * ‖v‖ ^ 2 = 0 := by
      linarith
    have hvNorm : ‖v‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hfirst).resolve_left hbeta.ne')
    exact sub_eq_zero.mp (norm_eq_zero.mp hvNorm)
  have hsurjective : Function.Surjective
      (deterministicModelOperator c rho beta x).toLinearMap :=
    LinearMap.surjective_of_injective
      (f := (deterministicModelOperator c rho beta x).toLinearMap) hinjective
  let modelEquiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective (deterministicModelOperator c rho beta x).toLinearMap
      ⟨hinjective, hsurjective⟩
  refine ⟨modelEquiv.toContinuousLinearEquiv, ?_⟩
  ext p
  rfl

/-- The canonical deterministic step solves the
positive-definite first-order equation of the quadratic model. -/
private noncomputable def canonicalDeterministicStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (deterministicModelOperator c rho beta x).inverse
    (-(gradient f x + EqualityConstrained.constraintGradient c x
      (multiplier + rho • c x)))

/-- The canonical deterministic step satisfies the
explicit first-order stationarity equation. -/
private lemma canonicalDeterministicStep_stationarity
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho •
          (c x + fderiv ℝ c x
            (canonicalDeterministicStep f c rho beta x multiplier))) +
      beta • canonicalDeterministicStep f c rho beta x multiplier = 0 := by
  let p := canonicalDeterministicStep f c rho beta x multiplier
  have hoperator : deterministicModelOperator c rho beta x p =
      -(gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho • c x)) := by
    have hinverse :=
      ((deterministicModelOperator_isInvertible c rho beta x hrho hbeta).inverse_apply_eq).1
        (rfl : p = p)
    exact hinverse.symm
  simp only [deterministicModelOperator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add,
    map_smul] at hoperator ⊢
  linear_combination (norm := module) hoperator

/-- At a stationary step, the quadratic model increase
is the sum of its penalty and proximal quadratic forms. -/
private lemma stepModel_sub_stepModel_eq_of_gradient_eq_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p q : EuclideanSpace ℝ (Fin n))
    (hstationary : gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p = 0) :
    stepModel f c rho beta x multiplier q -
        stepModel f c rho beta x multiplier p =
      (rho / 2) * ‖fderiv ℝ c x (q - p)‖ ^ 2 +
        (beta / 2) * ‖q - p‖ ^ 2 := by
  have hq : q = p + (q - p) := by module
  have hconstraint :
      c x + fderiv ℝ c x q =
        (c x + fderiv ℝ c x p) + fderiv ℝ c x (q - p) := by
    rw [hq, map_add]
    simp only [add_sub_cancel_left]
    abel
  have hobjective :
      ⟪gradient f x, q⟫_ℝ =
        ⟪gradient f x, p⟫_ℝ + ⟪gradient f x, q - p⟫_ℝ := by
    rw [hq, inner_add_right]
    simp only [add_sub_cancel_left]
  have hmultiplier :
      ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ =
        ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
          ⟪multiplier, fderiv ℝ c x (q - p)⟫_ℝ := by
    rw [hconstraint, inner_add_right]
  have hpenalty :
      ‖c x + fderiv ℝ c x q‖ ^ 2 =
        ‖c x + fderiv ℝ c x p‖ ^ 2 +
          2 * ⟪c x + fderiv ℝ c x p, fderiv ℝ c x (q - p)⟫_ℝ +
            ‖fderiv ℝ c x (q - p)‖ ^ 2 := by
    rw [hconstraint, norm_add_sq_real]
  have hproximal :
      ‖q‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
    rw [hq, norm_add_sq_real]
    simp only [add_sub_cancel_left]
  have hstationaryInner := congrArg (fun v ↦ ⟪v, q - p⟫_ℝ) hstationary
  simp only [inner_add_left, inner_smul_left,
    EqualityConstrained.constraintGradient_def,
    ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
    starRingEnd_apply, star_trivial] at hstationaryInner
  rw [stepModel_def, stepModel_def, hobjective, hmultiplier, hpenalty, hproximal,
    inner_add_left]
  linear_combination hstationaryInner

/-- The canonical deterministic step globally
minimizes its quadratic model. -/
private lemma canonicalDeterministicStep_minimizes
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    IsMinOn (stepModel f c rho beta x multiplier) Set.univ
      (canonicalDeterministicStep f c rho beta x multiplier) := by
  intro q hq
  have hdifference := stepModel_sub_stepModel_eq_of_gradient_eq_zero f c rho beta x
    multiplier (canonicalDeterministicStep f c rho beta x multiplier) q
    (canonicalDeterministicStep_stationarity f c rho beta x multiplier hrho hbeta)
  have hpenalty : 0 ≤ (rho / 2) *
      ‖fderiv ℝ c x (q - canonicalDeterministicStep f c rho beta x multiplier)‖ ^ 2 :=
    mul_nonneg (div_nonneg hrho.le (by norm_num)) (sq_nonneg _)
  have hproximal : 0 ≤ (beta / 2) *
      ‖q - canonicalDeterministicStep f c rho beta x multiplier‖ ^ 2 :=
    mul_nonneg (div_nonneg hbeta.le (by norm_num)) (sq_nonneg _)
  have hdifferenceNonnegative : 0 ≤
      stepModel f c rho beta x multiplier q -
        stepModel f c rho beta x multiplier
          (canonicalDeterministicStep f c rho beta x multiplier) := by
    rw [hdifference]
    exact add_nonneg hpenalty hproximal
  exact sub_nonneg.mp hdifferenceNonnegative

/-- The positive-penalty quadratic NR-LALM step model has exactly one global
minimizer. -/
theorem existsUniqueStepModelMinimizer
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    ∃! p : EuclideanSpace ℝ (Fin n),
      IsMinOn (stepModel f c rho beta x multiplier) Set.univ p := by
  let p := canonicalDeterministicStep f c rho beta x multiplier
  have hp : IsMinOn (stepModel f c rho beta x multiplier) Set.univ p :=
    canonicalDeterministicStep_minimizes f c rho beta x multiplier hrho hbeta
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hqzero := stepModelGradient_eq_zero_of_minimizes
    f c rho beta x multiplier q hq
  have hpzero := stepModelGradient_eq_zero_of_minimizes
    f c rho beta x multiplier p hp
  have hpair := stepModelGradientPairing f c rho beta x multiplier q p
  rw [hqzero, hpzero, sub_self, inner_zero_left] at hpair
  have hpenaltyNonnegative :
      0 ≤ rho * ‖fderiv ℝ c x (q - p)‖ ^ 2 :=
    mul_nonneg hrho.le (sq_nonneg _)
  have hproximalZero : beta * ‖q - p‖ ^ 2 = 0 := by
    nlinarith
  have hstepNormSq : ‖q - p‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hproximalZero).resolve_left hbeta.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hstepNormSq))

/-- A fixed-penalty NR-LALM transition adds the inverse-defined step to the primal
point and adds the penalty-scaled constraint residual at the updated point to the multiplier. -/
private noncomputable def canonicalDeterministicTransition
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let step := canonicalDeterministicStep f c rho beta state.1 state.2
  let nextPoint := state.1 + step
  (nextPoint, state.2 + rho • c nextPoint)

/-- Construct the infinite fixed-penalty NR-LALM run by iterating the minimizing
quadratic step and updating the multiplier at the new primal point. -/
noncomputable def ofPositiveParameters
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    Run f c rho beta x₀ multiplier₀ := by
  let transition := canonicalDeterministicTransition f c
    rho beta
  let state : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun k ↦ transition^[k] (x₀, multiplier₀)
  let point : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (state k).1
  let multiplier : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (state k).2
  let step : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    canonicalDeterministicStep f c rho beta (point k) (multiplier k)
  have hstateZero : state 0 = (x₀, multiplier₀) := by
    simp only [state, Function.iterate_zero_apply]
  have hstateSucc (k : ℕ) : state (k + 1) = transition (state k) := by
    simp only [state, Function.iterate_succ_apply']
  refine Run.ofSequences f c rho beta x₀ multiplier₀
    hrho hbeta point multiplier step ?_ ?_ ?_ ?_ ?_
  · simpa only [point] using congrArg Prod.fst hstateZero
  · simpa only [multiplier] using congrArg Prod.snd hstateZero
  · intro k
    simpa only [step] using canonicalDeterministicStep_minimizes f c
      rho beta (point k) (multiplier k)
      hrho hbeta
  · intro k
    have hnext := congrArg Prod.fst (hstateSucc k)
    simpa only [point, step, transition, canonicalDeterministicTransition] using hnext
  · intro k
    have hnext := congrArg Prod.snd (hstateSucc k)
    have hpointNext := congrArg Prod.fst (hstateSucc k)
    simp only [transition, canonicalDeterministicTransition] at hnext hpointNext
    rw [← hpointNext] at hnext
    simpa only [point, multiplier] using hnext

/-- Initialized admissible parameters give an infinite fixed-penalty NR-LALM run. -/
theorem baseNonempty (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀) :
    Nonempty (Run f c params.rho params.beta x₀ multiplier₀) :=
  ⟨ofPositiveParameters f c params.rho params.beta x₀ multiplier₀
    params.spec.1.2.2.1 params.spec.1.2.1⟩

/-- For initialized admissible parameters there is exactly one infinite fixed-penalty
NR-LALM run starting at the specified point and multiplier. -/
theorem baseExistsUnique (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀) :
    ∃! run : Run f c params.rho params.beta x₀ multiplier₀, run.point 0 = x₀ := by
  obtain ⟨run⟩ := baseNonempty h params
  exact ⟨run, run.point_zero, fun other _ ↦ eq other run⟩

end LALM.Run

end
