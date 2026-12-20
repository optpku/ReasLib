/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Logarithmic barriers and Newton steps

The reciprocal logarithm `log (1 / c)` decreases on positive slacks and grows without
bound as the slack approaches zero from above. The module gives a sufficient stationarity
condition for minimizing a scalar quadratic with this barrier. It also defines the
log-barrier multipliers, Newton matrix, stationarity residual, and Newton direction for
a finite family of constraints.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

public section

noncomputable section

open scoped BigOperators Gradient

namespace LogBarrier

variable {n m : ℕ}

/-- The total real logarithmic barrier `c ↦ log (1 / c)`. -/
@[expose] def logReciprocal (c : ℝ) : ℝ :=
  Real.log (1 / c)

/-- The logarithmic barrier `c ↦ log (1 / c)` diverges to `+∞` as `c → 0+`. -/
theorem largeNearZero :
    ∀ R : ℝ, ∃ δ > 0, ∀ ⦃c : ℝ⦄, 0 < c → c < δ → R < Real.log (1 / c) := by
  intro R
  refine ⟨Real.exp (-R), Real.exp_pos _, ?_⟩
  intro c hc hδ
  have h_inv : Real.exp R < 1 / c := by
    have h' : 1 / Real.exp (-R) < 1 / c :=
      one_div_lt_one_div_of_lt hc hδ
    simpa [one_div, Real.exp_neg] using h'
  simpa using Real.log_lt_log (Real.exp_pos R) h_inv

/-- The logarithmic barrier `c ↦ log (1 / c)` is antitone on the positive half-line. -/
theorem antitone
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : c₁ < c₂) :
    Real.log (1 / c₂) ≤ Real.log (1 / c₁) := by
  have h_inv : 1 / c₂ < 1 / c₁ :=
    one_div_lt_one_div_of_lt hc₁ h
  exact le_of_lt <| Real.log_lt_log (one_div_pos.2 <| lt_trans hc₁ h) h_inv

/-- If `a` and the barrier weight `μ` are positive, a positive point `y` satisfying
`2 * a * y^2 + b * y = μ` minimizes the quadratic logarithmic barrier objective
`t ↦ a * t^2 + b * t + μ * log (1 / t)` on the positive half-line. -/
theorem isMinOn_quadratic_add_logReciprocal_of_stationary
    {a b μ y : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hy : 0 < y)
    (hstationary : 2 * a * y ^ 2 + b * y = μ) :
    IsMinOn (fun t : ℝ ↦ a * t ^ 2 + b * t + μ * logReciprocal t) (Set.Ioi 0) y := by
  apply isMinOn_iff.mpr
  intro t ht
  have ht_pos : 0 < t := ht
  have hlog_gap : 0 ≤ t / y - 1 - Real.log (t / y) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos ht_pos hy))
  have hslope : μ / y = 2 * a * y + b := by
    apply (div_eq_iff hy.ne').mpr
    calc
      μ = 2 * a * y ^ 2 + b * y := hstationary.symm
      _ = (2 * a * y + b) * y := by ring
  have hlinear : μ * (t / y) = (2 * a * y + b) * t := by
    calc
      μ * (t / y) = (μ / y) * t := by ring
      _ = (2 * a * y + b) * t := by rw [hslope]
  have hgap :
      (a * t ^ 2 + b * t + μ * logReciprocal t) -
          (a * y ^ 2 + b * y + μ * logReciprocal y) =
        a * (t - y) ^ 2 + μ * (t / y - 1 - Real.log (t / y)) := by
    simp only [logReciprocal, one_div, Real.log_inv]
    rw [Real.log_div ht_pos.ne' hy.ne']
    rw [show μ * (t / y - 1 - (Real.log t - Real.log y)) =
      μ * (t / y) - μ - μ * (Real.log t - Real.log y) by ring, hlinear]
    linear_combination -hstationary
  apply sub_nonneg.mp
  rw [hgap]
  exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg hμ.le hlog_gap)

/-- The log-barrier multiplier is `λᵢ = 1 / (σ * cᵢ(x))` at penalty parameter `σ`. -/
@[expose] def multiplier
    (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  1 / (σ * constraint i x)

/-- The log-barrier Newton matrix is the objective Hessian minus the multiplier-weighted
constraint Hessians, plus the outer products of the constraint gradients weighted by
`λᵢ / cᵢ(x)`. -/
@[expose] def newtonMatrix
    (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (objectiveHessian : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (constraintHessian : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  objectiveHessian x -
    ∑ i : Fin m, multiplier constraint σ x i • constraintHessian i x +
    ∑ i : Fin m,
      (multiplier constraint σ x i / constraint i x) •
        Matrix.vecMulVec
          (EuclideanSpace.equiv (Fin n) ℝ (∇ (constraint i) x))
          (EuclideanSpace.equiv (Fin n) ℝ (∇ (constraint i) x))

/-- The log-barrier Newton matrix is nonsingular when its determinant is a unit. -/
@[expose] def NewtonMatrixNonsingular
    (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (objectiveHessian : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (constraintHessian : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUnit (newtonMatrix constraint objectiveHessian constraintHessian σ x).det

/-- The log-barrier Newton residual is `∇ f(x) - ∑ i, λᵢ ∇ cᵢ(x)`. -/
@[expose] def newtonResidual
    (objective : EuclideanSpace ℝ (Fin n) → ℝ) (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∇ objective x -
    ∑ i : Fin m, multiplier constraint σ x i • ∇ (constraint i) x

/-- The log-barrier Newton direction is the negated Euclidean action of the inverse
Newton matrix on the residual. -/
@[expose] def direction
    (objective : EuclideanSpace ℝ (Fin n) → ℝ) (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (objectiveHessian : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (constraintHessian : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(Matrix.toEuclideanLin
      ((newtonMatrix constraint objectiveHessian constraintHessian σ x)⁻¹)
      (newtonResidual objective constraint σ x))

end LogBarrier
