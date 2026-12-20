/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# One-dimensional conic-model updates

The conic model computes a new step from the objective values and derivatives
at two successive iterates and the step between them. The formulas first
compute a square-root quantity and then use it with the endpoint slopes
to obtain the next step. A recorded trajectory starts at index one and
requires a nonnegative radicand and nonzero divisors at every update.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

public section

noncomputable section

namespace LineSearch.ConicModel

/-- The radicand for the one-dimensional conic-model quantity `ρ_k`, computed from
endpoint values `fk`, `fkNext`, endpoint slopes `fDerivk`, `fDerivNext`,
and the step `sk`. -/
@[expose] def rhoRadicand (fk fkNext fDerivk fDerivNext sk : ℝ) : ℝ :=
  (fk - fkNext) ^ 2 - (fDerivk * sk) * (fDerivNext * sk)

/-- The one-dimensional conic-model quantity `ρ_k`, the real square root of the
radicand determined by the endpoint values, endpoint slopes, and step `sk`. -/
@[expose] def rho (fk fkNext fDerivk fDerivNext sk : ℝ) : ℝ :=
  Real.sqrt (rhoRadicand fk fkNext fDerivk fDerivNext sk)

/-- The denominator for the one-dimensional conic-model quantity `γ_k`, given by
the difference of endpoint values `fk - fkNext` plus `rho`. -/
@[expose] def gammaDenominator (fk fkNext rho : ℝ) : ℝ :=
  fk - fkNext + rho

/-- The one-dimensional conic-model quantity `γ_k`, given by the negated initial
slope times `sk`, divided by the denominator determined by `fk`, `fkNext`, and `rho`. -/
@[expose] def gamma (fk fkNext fDerivk sk rho : ℝ) : ℝ :=
  -(fDerivk * sk) / gammaDenominator fk fkNext rho

/-- The denominator in the one-dimensional conic-model update for `s_(k + 1)`,
computed from `gamma` and the ratio of endpoint slopes `fDerivk / fDerivNext`. -/
@[expose] def stepDenominator (gamma fDerivk fDerivNext : ℝ) : ℝ :=
  (1 / gamma ^ 3) * (fDerivk / fDerivNext) - 1

/-- The next one-dimensional conic-model step `s_(k + 1)`, obtained by dividing
`sk` by the step denominator computed from `gamma` and the endpoint slopes. -/
@[expose] def nextStep (sk gamma fDerivk fDerivNext : ℝ) : ℝ :=
  sk / stepDenominator gamma fDerivk fDerivNext

/-- A one-dimensional conic-model trajectory for a real objective `f` has initial
point `x1` and step `s1` and natural-number-indexed sequences `x`, `s`, `rho`,
and `gamma`. The initial conditions hold at index 1, and at each index `k ≥ 1`
the trajectory records differentiability at `x k` and the updates for the iterate,
the conic-model quantities, and the next step. These updates sample `f` and
`deriv f` at successive iterates and require a nonnegative radicand and nonzero
divisors. -/
structure Trajectory (f : ℝ → ℝ) where
  x1 : ℝ
  s1 : ℝ
  x : ℕ → ℝ
  s : ℕ → ℝ
  rho : ℕ → ℝ
  gamma : ℕ → ℝ
  x_one : x 1 = x1
  s_one : s 1 = s1
  hasDerivAt : ∀ ⦃k : ℕ⦄, 1 ≤ k → HasDerivAt f (deriv f (x k)) (x k)
  iterate_update : ∀ ⦃k : ℕ⦄, 1 ≤ k → x (k + 1) = x k + s k
  rhoRadicand_nonneg :
    ∀ ⦃k : ℕ⦄, 1 ≤ k →
      0 ≤
        rhoRadicand
          (f (x k))
          (f (x (k + 1)))
          (deriv f (x k))
          (deriv f (x (k + 1)))
          (s k)
  rho_update :
    ∀ ⦃k : ℕ⦄, 1 ≤ k →
      rho k =
        _root_.LineSearch.ConicModel.rho
          (f (x k))
          (f (x (k + 1)))
          (deriv f (x k))
          (deriv f (x (k + 1)))
          (s k)
  gammaDenominator_ne_zero :
    ∀ ⦃k : ℕ⦄, 1 ≤ k →
      gammaDenominator (f (x k)) (f (x (k + 1))) (rho k) ≠ 0
  gamma_update :
    ∀ ⦃k : ℕ⦄, 1 ≤ k →
      gamma k =
        _root_.LineSearch.ConicModel.gamma
          (f (x k))
          (f (x (k + 1)))
          (deriv f (x k))
          (s k)
          (rho k)
  gamma_ne_zero : ∀ ⦃k : ℕ⦄, 1 ≤ k → gamma k ≠ 0
  nextDeriv_ne_zero : ∀ ⦃k : ℕ⦄, 1 ≤ k → deriv f (x (k + 1)) ≠ 0
  stepDenominator_ne_zero :
    ∀ ⦃k : ℕ⦄, 1 ≤ k →
      stepDenominator (gamma k) (deriv f (x k)) (deriv f (x (k + 1))) ≠ 0
  step_update :
    ∀ ⦃k : ℕ⦄, 1 ≤ k →
      s (k + 1) =
        nextStep (s k) (gamma k) (deriv f (x k)) (deriv f (x (k + 1)))

/-- Construct a conic-model trajectory for `f` from sequences satisfying the
differentiability, update, and validity laws at every `k ≥ 1`. The initial point
and step are `x 1` and `s 1`. -/
def Trajectory.ofSequences (f : ℝ → ℝ) (x s ρ γ : ℕ → ℝ)
    (hasDerivAt : ∀ ⦃k : ℕ⦄, 1 ≤ k → HasDerivAt f (deriv f (x k)) (x k))
    (iterate_update : ∀ ⦃k : ℕ⦄, 1 ≤ k → x (k + 1) = x k + s k)
    (rhoRadicand_nonneg :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        0 ≤ rhoRadicand (f (x k)) (f (x (k + 1)))
          (deriv f (x k)) (deriv f (x (k + 1))) (s k))
    (rho_update :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        ρ k = _root_.LineSearch.ConicModel.rho (f (x k)) (f (x (k + 1)))
          (deriv f (x k)) (deriv f (x (k + 1))) (s k))
    (gammaDenominator_ne_zero :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        gammaDenominator (f (x k)) (f (x (k + 1))) (ρ k) ≠ 0)
    (gamma_update :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        γ k = _root_.LineSearch.ConicModel.gamma (f (x k)) (f (x (k + 1)))
          (deriv f (x k)) (s k) (ρ k))
    (gamma_ne_zero : ∀ ⦃k : ℕ⦄, 1 ≤ k → γ k ≠ 0)
    (nextDeriv_ne_zero : ∀ ⦃k : ℕ⦄, 1 ≤ k → deriv f (x (k + 1)) ≠ 0)
    (stepDenominator_ne_zero :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        stepDenominator (γ k) (deriv f (x k)) (deriv f (x (k + 1))) ≠ 0)
    (step_update :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        s (k + 1) = nextStep (s k) (γ k) (deriv f (x k)) (deriv f (x (k + 1)))) :
    Trajectory f where
  x1 := x 1
  s1 := s 1
  x := x
  s := s
  rho := ρ
  gamma := γ
  x_one := rfl
  s_one := rfl
  hasDerivAt := hasDerivAt
  iterate_update := iterate_update
  rhoRadicand_nonneg := rhoRadicand_nonneg
  rho_update := rho_update
  gammaDenominator_ne_zero := gammaDenominator_ne_zero
  gamma_update := gamma_update
  gamma_ne_zero := gamma_ne_zero
  nextDeriv_ne_zero := nextDeriv_ne_zero
  stepDenominator_ne_zero := stepDenominator_ne_zero
  step_update := step_update

/-- The stored iterate sequence `A.x` of the conic-model trajectory `A` at all
natural-number indices. -/
@[expose] def Trajectory.iterates {f : ℝ → ℝ} (A : Trajectory f) : ℕ → ℝ :=
  A.x

end LineSearch.ConicModel
