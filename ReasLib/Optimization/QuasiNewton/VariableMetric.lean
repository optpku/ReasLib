/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Variable-metric gradient iterations

Starting from `x₀` and the identity inverse metric, the recursion
subtracts `hₖ Hₖ ∇f(xₖ)` from the current iterate. A supplied
quasi-Newton rule computes the next inverse metric from the step index,
the two iterates, their gradients, and the current inverse metric.
`VariableMetricMethod` records the gradient, positivity of the step
sizes, and positive definiteness of the inverse metrics. Inverting
those matrices gives the metric form of the unit-step iteration.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 1.
-/

@[expose] public section

open scoped Gradient

noncomputable section

variable {n : ℕ}

namespace VariableMetric

/-- The recursive state `(xₖ, Hₖ)` starts at the initial point `x₀` and the identity matrix.
Each step subtracts the inverse-metric gradient scaled by `hₖ`, then computes `Hₖ₊₁` from the
step index, both points, their gradients, and `Hₖ` using the supplied quasi-Newton update. -/
def state
    (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (x0, 1)
  | k + 1 =>
      let current := state stepSize f x0 update k
      let xk := current.1
      let Hk := current.2
      let xNext := xk - stepSize k • Hk.toEuclideanLin (∇ f xk)
      (xNext, update k xk xNext (∇ f xk) (∇ f xNext) Hk)

/-- The iterate sequence `xₖ` generated from `x₀`, `hₖ`, and the chosen
quasi-Newton update rule. -/
abbrev iterates
    (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ (state stepSize f x0 update k).1

/-- The inverse-metric sequence `Hₖ` generated from `x₀`, `hₖ`, and the chosen
quasi-Newton update rule. -/
abbrev inverseMetrics
    (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  fun k ↦ (state stepSize f x0 update k).2

section

variable (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)

/-- The variable-metric iterate sequence starts at the prescribed initial point `x₀`. -/
@[simp] theorem iterates_zero :
    iterates stepSize f x0 update 0 = x0 :=
  rfl

/-- The variable-metric inverse-metric sequence starts from the identity matrix `H₀ = Iₙ`. -/
@[simp] theorem inverseMetrics_zero :
    inverseMetrics stepSize f x0 update 0 = 1 :=
  rfl

/-- The canonical variable-metric iterates satisfy the inverse-metric gradient recursion
`xₖ₊₁ = xₖ - hₖ Hₖ ∇ f(xₖ)`. -/
theorem iterates_succ (k : ℕ) :
    iterates stepSize f x0 update (k + 1) =
      iterates stepSize f x0 update k -
        stepSize k •
          (inverseMetrics stepSize f x0 update k).toEuclideanLin
            (∇ f (iterates stepSize f x0 update k)) := by
  simp [iterates, inverseMetrics, state]

/-- The inverse-metric update takes the step index, the current and successor iterates,
their gradients, and the current inverse metric. -/
theorem inverseMetrics_succ (k : ℕ) :
    inverseMetrics stepSize f x0 update (k + 1) =
      update k
        (iterates stepSize f x0 update k)
        (iterates stepSize f x0 update (k + 1))
        (∇ f (iterates stepSize f x0 update k))
        (∇ f (iterates stepSize f x0 update (k + 1)))
        (inverseMetrics stepSize f x0 update k) := by
  simp [iterates, inverseMetrics, state]

end

end VariableMetric

/-- A variable metric method is determined by a step-size schedule `hₖ` and a quasi-Newton update
rule for `Hₖ₊₁`. Its iterate and inverse-metric sequences are the canonical recursive ones generated from that data. The structure
records that `f` has the displayed gradients along those iterates, every step size is positive,
and every generated inverse metric is positive definite. -/
structure VariableMetricMethod
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) where
  /-- The step size used at each index. -/
  stepSize : ℕ → ℝ
  /-- The rule producing the next inverse metric from the step index, successive points and
  gradients, and the current inverse metric. -/
  update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- The gradient exists at each generated iterate and agrees with the displayed gradient. -/
  hasGradientAt (k : ℕ) :
    HasGradientAt
      f
      (∇ f (VariableMetric.iterates stepSize f x0 update k))
      (VariableMetric.iterates stepSize f x0 update k)
  /-- Every step size is positive. -/
  stepSize_pos (k : ℕ) : 0 < stepSize k
  /-- Every generated inverse metric is positive definite. -/
  inverseMetric_posDef (k : ℕ) :
    (VariableMetric.inverseMetrics stepSize f x0 update k).PosDef

namespace VariableMetricMethod

/-- The iterate sequence generated by the canonical variable-metric recursion. -/
def x
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) : ℕ → EuclideanSpace ℝ (Fin n) :=
  VariableMetric.iterates method.stepSize f x0 method.update

/-- The inverse-metric sequence generated by the canonical variable-metric recursion. -/
def inverseMetric
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  VariableMetric.inverseMetrics method.stepSize f x0 method.update

/-- A variable metric method starts from the prescribed initial point `x₀`. -/
@[simp] theorem x_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) :
    method.x 0 = x0 :=
  VariableMetric.iterates_zero method.stepSize f x0 method.update

/-- The inverse-metric sequence of a variable metric method starts from `H₀ = Iₙ`. -/
@[simp] theorem inverseMetric_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) :
    method.inverseMetric 0 = 1 :=
  VariableMetric.inverseMetrics_zero method.stepSize f x0 method.update

/-- The displayed `∇ f (xₖ)` is the genuine gradient at every iterate of a variable metric
method. -/
theorem hasGradientAt_iterate
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    HasGradientAt f (∇ f (method.x k)) (method.x k) := by
  simpa [x] using method.hasGradientAt k

/-- The objective is differentiable at every iterate of a variable metric method. -/
theorem differentiableAt_iterate
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    DifferentiableAt ℝ f (method.x k) :=
  (method.hasGradientAt_iterate k).differentiableAt

/-- The iterates of a variable metric method satisfy the inverse-metric gradient update
`xₖ₊₁ = xₖ - hₖ Hₖ ∇ f(xₖ)`. -/
theorem x_succ
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    method.x (k + 1) =
      method.x k -
        method.stepSize k • (method.inverseMetric k).toEuclideanLin (∇ f (method.x k)) := by
  simpa [x, inverseMetric] using
    VariableMetric.iterates_succ method.stepSize f x0 method.update k

/-- The generated inverse metrics satisfy the chosen quasi-Newton update rule. -/
theorem inverseMetric_succ
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    method.inverseMetric (k + 1) =
      method.update k
        (method.x k)
        (method.x (k + 1))
        (∇ f (method.x k))
        (∇ f (method.x (k + 1)))
        (method.inverseMetric k) := by
  simpa [x, inverseMetric] using
    VariableMetric.inverseMetrics_succ method.stepSize f x0 method.update k

/-- The metric matrix `Gₖ` associated to the inverse metric `Hₖ` is its matrix inverse. -/
def metric
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (method.inverseMetric k)⁻¹

/-- Every derived metric matrix of a variable metric method is positive definite. -/
theorem metric_posDef
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    (method.metric k).PosDef :=
  (method.inverseMetric_posDef k).inv

/-- Inverting the derived metric sequence recovers the original inverse-metric sequence. -/
@[simp] theorem metric_inv_eq_inverseMetric
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    (method.metric k)⁻¹ = method.inverseMetric k :=
  Matrix.nonsing_inv_nonsing_inv (method.inverseMetric k)
    ((Matrix.isUnit_iff_isUnit_det _).mp (method.inverseMetric_posDef k).isUnit)

/-- The derived metric sequence starts from the identity matrix. -/
@[simp] theorem metric_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) :
    method.metric 0 = 1 := by
  simp [metric]

/-- Under the unit-step specialization `hₖ = 1`, the variable-metric recursion takes the
form `xₖ₊₁ = xₖ - Gₖ⁻¹ ∇ f(xₖ)` in terms of the derived metric sequence `Gₖ = Hₖ⁻¹`. -/
theorem x_succ_eq_sub_metric_inv_gradient
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0)
    (hstep : method.stepSize = 1) (k : ℕ) :
    method.x (k + 1) =
      method.x k -
        ((method.metric k)⁻¹).toEuclideanLin (∇ f (method.x k)) := by
  simpa [hstep, method.metric_inv_eq_inverseMetric k] using method.x_succ k

/-- The search direction at step `k` is the inverse metric applied to the gradient. The iterate
update subtracts this direction scaled by the step size. -/
def searchDirection
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (method.inverseMetric k).toEuclideanLin (∇ f (method.x k))

/-- The iterate recursion is the step-size-scaled search-direction update. -/
theorem x_succ_eq_sub_stepSize_smul_searchDirection
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ) :
    method.x (k + 1) = method.x k - method.stepSize k • method.searchDirection k := by
  simpa [searchDirection] using method.x_succ k

end VariableMetricMethod
