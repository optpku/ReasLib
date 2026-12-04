/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quadratic interpolation of a line-search profile

The interpolant fits the profile values at zero and at a trial parameter,
and it uses a prescribed initial slope. At a zero trial parameter it
reduces to an affine function. For a nonzero trial parameter and nonzero
interpolation residual, the stationary parameter is given by an explicit
quotient. Expanding about a stationary point expresses the value difference
as the signed quadratic coefficient times the squared displacement.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

noncomputable section

namespace LineSearch

/-- The quadratic interpolant with values `φ 0` and `φ τ₀` at zero and the trial
step, and slope `d₀` at zero. When `τ₀ = 0`, it is affine with the same initial slope. -/
@[expose] def quadraticInterpolant (φ : ℝ → ℝ) (τ₀ d₀ : ℝ) : ℝ → ℝ :=
  fun τ ↦ φ 0 + d₀ * τ + ((φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2) * τ ^ 2

/-- Evaluating `quadraticInterpolant` at `0` recovers `φ 0`. -/
theorem quadraticInterpolant_apply_zero (φ : ℝ → ℝ) (τ₀ d₀ : ℝ) :
    quadraticInterpolant φ τ₀ d₀ 0 = φ 0 := by
  -- Expand the interpolant and evaluate each polynomial term at `0`.
  simp [quadraticInterpolant]

/-- The derivative of `quadraticInterpolant φ τ₀ d₀` at `τ` is the affine
function obtained by differentiating its quadratic term. -/
theorem quadraticInterpolant_hasDerivAt (φ : ℝ → ℝ) (τ₀ d₀ τ : ℝ) :
    HasDerivAt (quadraticInterpolant φ τ₀ d₀)
      (d₀ + 2 * ((φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2) * τ) τ := by
  let a := (φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2
  have hq :
      quadraticInterpolant φ τ₀ d₀ = fun t ↦ φ 0 + d₀ * t + a * t ^ 2 := by
    -- Normalize the interpolant to a sum of elementary differentiable terms.
    funext t
    simp [quadraticInterpolant, a]
  have hsum :
      (fun t ↦ φ 0 + d₀ * t + a * t ^ 2) =
        (fun x ↦ φ 0) + ((fun y ↦ d₀ * id y) + fun y ↦ a * y ^ 2) := by
    -- Match the interpolant with the sum structure produced by derivative rules.
    funext t
    simp
    ring
  have hder :
      d₀ + 2 * ((φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2) * τ =
        0 + (d₀ * 1 + a * ((2 : ℝ) * τ ^ (2 - 1))) := by
    -- The derivative of the quadratic term reduces to the expected affine slope.
    simp only [a, Nat.reduceSubDiff, pow_one, zero_add, mul_one]
    ring
  rw [hq]
  rw [hsum]
  rw [hder]
  exact (hasDerivAt_const τ (φ 0)).add
    (((hasDerivAt_id τ).const_mul d₀).add ((hasDerivAt_pow 2 τ).const_mul a))

/-- The derivative of `quadraticInterpolant` is its expected affine slope
function. -/
theorem quadraticInterpolant_deriv (φ : ℝ → ℝ) (τ₀ d₀ τ : ℝ) :
    deriv (quadraticInterpolant φ τ₀ d₀) τ =
      d₀ + 2 * ((φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2) * τ :=
  (quadraticInterpolant_hasDerivAt φ τ₀ d₀ τ).deriv

/-- The quadratic interpolant has derivative `d₀` at `0`. -/
theorem quadraticInterpolant_hasDerivAt_zero (φ : ℝ → ℝ) (τ₀ d₀ : ℝ) :
    HasDerivAt (quadraticInterpolant φ τ₀ d₀) d₀ 0 := by
  simpa using quadraticInterpolant_hasDerivAt φ τ₀ d₀ 0

/-- Evaluating `quadraticInterpolant` at `τ₀` recovers `φ τ₀`. -/
theorem quadraticInterpolant_apply_trial (φ : ℝ → ℝ) (τ₀ d₀ : ℝ) :
    quadraticInterpolant φ τ₀ d₀ τ₀ = φ τ₀ := by
  by_cases hτ₀ : τ₀ = 0
  · -- The degenerate branch collapses to the value at `0`.
    subst hτ₀
    simp [quadraticInterpolant]
  · -- For `τ₀ ≠ 0`, clear the denominator and simplify the polynomial identity.
    unfold quadraticInterpolant
    field_simp [hτ₀]
    ring

/-- For a nonzero trial step and nonzero interpolation residual, a stationary point
of the quadratic interpolant equals the explicit quotient with supplied slope `d₀`. -/
theorem quadraticInterpolant_stationaryPoint_formula {φ : ℝ → ℝ} {τ₀ d₀ τ₁ : ℝ}
    (hτ₀ : τ₀ ≠ 0) (hden : φ τ₀ - φ 0 - d₀ * τ₀ ≠ 0)
    (hstat : deriv (quadraticInterpolant φ τ₀ d₀) τ₁ = 0) :
    τ₁ = -d₀ * τ₀ ^ 2 / (2 * (φ τ₀ - φ 0 - d₀ * τ₀)) := by
  -- Rewrite stationarity as a linear equation in `τ₁`.
  rw [quadraticInterpolant_deriv] at hstat
  have htwo : (2 : ℝ) ≠ 0 := by
    norm_num
  have htwoDen : 2 * (φ τ₀ - φ 0 - d₀ * τ₀) ≠ 0 := mul_ne_zero htwo hden
  -- Clear denominators and solve the resulting scalar equation.
  field_simp [hτ₀, hden, htwoDen] at hstat ⊢
  nlinarith

/-- At a stationary point `τ₁`, the quadratic interpolant differs from its stationary
value by its signed quadratic coefficient times `(τ - τ₁) ^ 2`. -/
theorem quadraticInterpolant_sub_stationary_eq {φ : ℝ → ℝ} {τ₀ d₀ τ₁ : ℝ}
    (hstat : deriv (quadraticInterpolant φ τ₀ d₀) τ₁ = 0) (τ : ℝ) :
    quadraticInterpolant φ τ₀ d₀ τ - quadraticInterpolant φ τ₀ d₀ τ₁ =
      ((φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2) * (τ - τ₁) ^ 2 := by
  let a := (φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2
  have hq :
      quadraticInterpolant φ τ₀ d₀ = fun t ↦ φ 0 + d₀ * t + a * t ^ 2 := by
    -- Keep the interpolant in a stable polynomial normal form.
    funext t
    simp [quadraticInterpolant, a]
  have hstat' : d₀ + 2 * a * τ₁ = 0 := by
    -- Translate stationarity into the vanishing of the affine derivative.
    rw [quadraticInterpolant_deriv] at hstat
    simpa [a, mul_assoc, mul_left_comm, mul_comm] using hstat
  have hd : d₀ = -2 * a * τ₁ := by
    nlinarith [hstat']
  have ha : (φ τ₀ - φ 0 - d₀ * τ₀) / τ₀ ^ 2 = a := by
    rfl
  rw [hq, ha, hd]
  -- Completing the square isolates the stationary value.
  ring

end LineSearch
