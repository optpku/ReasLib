/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import ReasLib.Analysis.Convex.StrongConvex.Hessian
public import ReasLib.Optimization.Algorithms.Newton.System
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic gradient decrease in Newton's method

For a twice continuously differentiable, strongly convex objective on a
finite-dimensional real inner product space, the Hessian is invertible
everywhere. This allows Newton iteration on the stationarity equation.

If the Hessian is `L₃`-Lipschitz and the strong-convexity modulus is
`σ₂ > 0`, the module gives a quadratic gradient-norm bound for steps from
the region `4 L₃ ‖∇f(x)‖ ≤ σ₂²`. It uses the Newton equation to cancel
the linear part of the gradient expansion.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 4.
-/

public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Newton

/-- The quadratic Newton threshold region consists of points satisfying
`4 L₃ ‖∇ f(x)‖ ≤ σ₂²`. For `L₃ = 0` it is the whole space. -/
@[expose] def quadraticGradientRegion
    (f : E → ℝ) (σ2 : ℝ) (L3 : NNReal) : Set E :=
  {x | 4 * (L3 : ℝ) * ‖∇ f x‖ ≤ σ2 ^ (2 : ℕ)}

/-- Membership in `quadraticGradientRegion f σ₂ L₃` is exactly the threshold inequality
`4 L₃ ‖∇ f(x)‖ ≤ σ₂²`. -/
theorem mem_quadraticGradientRegion_iff
    {f : E → ℝ} {σ2 : ℝ} {L3 : NNReal} {x : E} :
    x ∈ quadraticGradientRegion f σ2 L3 ↔
      4 * (L3 : ℝ) * ‖∇ f x‖ ≤ σ2 ^ (2 : ℕ) :=
  Iff.rfl

end Newton

namespace StrongConvexOn

/-- For a `C²` function, whole-space strong convexity forces each Hessian to expand norms by
at least the strong-convexity modulus. -/
private theorem hessian_apply_norm_ge_sigma_mul_norm
    {σ2 : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2)
    (hf_C2 : ContDiff ℝ 2 f) (x u : E) :
    σ2 * ‖u‖ ≤ ‖(fderiv ℝ (∇ f) x) u‖ := by
  have hquad : σ2 * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f x u) u :=
    (strongConvexOn_iff_hessian_quadratic_form_lower_bound
      (Q := Set.univ) hσ2 convex_univ (by simp) hf_C2.continuous.continuousOn
      (by simpa using hf_C2.contDiffOn)).1 hf x (by simp) u
  by_cases hu : u = 0
  · simp [hu]
  -- For nonzero `u`, combine the quadratic-form lower bound with Cauchy-Schwarz and cancel `‖u‖`.
  · have hinner_le : inner ℝ (hessian f x u) u ≤ ‖hessian f x u‖ * ‖u‖ := by
      exact le_trans (le_abs_self _) <| by
        simpa [real_inner_comm] using abs_real_inner_le_norm (hessian f x u) u
    have hmul : σ2 * ‖u‖ ^ (2 : ℕ) ≤ ‖hessian f x u‖ * ‖u‖ := le_trans hquad hinner_le
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmul' : σ2 * ‖u‖ * ‖u‖ ≤ ‖hessian f x u‖ * ‖u‖ := by
      simpa [pow_two, mul_assoc] using hmul
    have hdiv := (mul_le_mul_iff_of_pos_right hu_norm_pos).mp hmul'
    simpa [hessian_def] using hdiv

variable [FiniteDimensional ℝ E]

/-- The derivative of the gradient of a `C²` function with positive whole-space strong-convexity
modulus has nonzero determinant at every point of a finite-dimensional space. -/
private theorem gradient_det_ne_zero
    {σ2 : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2)
    (hf_C2 : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (∇ f) x).det ≠ 0 := by
  -- A nonzero kernel vector would contradict the Hessian norm lower bound.
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hker
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hu_zero : (fderiv ℝ (∇ f) x) u = 0 := hu_mem
  have hnorm_le : σ2 * ‖u‖ ≤ 0 := by
    simpa [hu_zero] using hf.hessian_apply_norm_ge_sigma_mul_norm hσ2 hf_C2 x u
  have hprod_pos : 0 < σ2 * ‖u‖ := by
    positivity
  linarith

/-- Whole-space strong convexity and `C²` regularity canonically place every point in the
admissible Newton domain for the stationarity system `∇ f = 0` when the modulus is positive.
The resulting subtype point has ambient value `x`. -/
abbrev newtonPoint
    {σ2 : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2)
    (hf_C2 : ContDiff ℝ 2 f) (x : E) :
    NewtonSystem.AdmissiblePoint (∇ f) :=
  ⟨x, by exact gradient_det_ne_zero hf hσ2 hf_C2 x⟩

/-- For a `C²` function with `L₃`-Lipschitz Hessian and positive whole-space strong-convexity
modulus `σ₂`, a Newton step from the quadratic gradient threshold region yields gradient norm
at most `(4 L₃ / σ₂²) ‖∇ f(x)‖²`. -/
theorem norm_gradient_newtonStep_le_of_mem_region
    {σ2 : ℝ} {L3 : NNReal} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2)
    (hf_hessian : f ∈ Set.ofPred (HasLipschitzContinuousHessian L3))
    (x : E) (_hx : x ∈ Newton.quadraticGradientRegion f σ2 L3) :
    ‖∇ f (NewtonSystem.step (∇ f) (hf.newtonPoint hσ2 hf_hessian.contDiff x))‖ ≤
      (4 * (L3 : ℝ) / σ2 ^ (2 : ℕ)) * ‖∇ f x‖ ^ (2 : ℕ) := by
  let p : NewtonSystem.AdmissiblePoint (∇ f) := hf.newtonPoint hσ2 hf_hessian.contDiff x
  let T : E := NewtonSystem.step (∇ f) p
  have hstep_lin : hessian f x (T - x) = -∇ f x := by
    -- The Newton correction exactly cancels the linearized gradient.
    rw [hessian_def]
    exact NewtonSystem.step_linearization (∇ f) p
  have hdeviation := HasLipschitzContinuousHessian.gradient_remainder_le hf_hessian x T
  have hgrad_le : ‖∇ f T‖ ≤ ((L3 : ℝ) / 2) * ‖T - x‖ ^ (2 : ℕ) := by
    -- Rewrite the Taylor remainder bound using the Newton cancellation identity.
    calc
      ‖∇ f T‖ = ‖∇ f T - ∇ f x - hessian f x (T - x)‖ := by
        rw [hstep_lin]
        simp
      _ ≤ ((L3 : ℝ) / 2) * ‖T - x‖ ^ (2 : ℕ) := hdeviation
  have hstep_norm : σ2 * ‖T - x‖ ≤ ‖∇ f x‖ := by
    -- Strong convexity bounds the Newton displacement by the inverse Hessian margin.
    calc
      σ2 * ‖T - x‖ ≤ ‖hessian f x (T - x)‖ := by
        simpa [hessian_def] using
          hf.hessian_apply_norm_ge_sigma_mul_norm hσ2 hf_hessian.contDiff x (T - x)
      _ = ‖∇ f x‖ := by rw [hstep_lin]; simp
  have hstep_dist : ‖T - x‖ ≤ ‖∇ f x‖ / σ2 := by
    exact (le_div_iff₀ hσ2).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hstep_norm)
  have hstrong :
      ‖∇ f T‖ ≤ (((L3 : ℝ) / 2) / σ2 ^ (2 : ℕ)) * ‖∇ f x‖ ^ (2 : ℕ) := by
    calc
      ‖∇ f T‖ ≤ ((L3 : ℝ) / 2) * ‖T - x‖ ^ (2 : ℕ) := hgrad_le
      _ ≤ ((L3 : ℝ) / 2) * (‖∇ f x‖ / σ2) ^ (2 : ℕ) := by
          gcongr
      _ = ((L3 : ℝ) / 2) * (‖∇ f x‖ ^ (2 : ℕ) / σ2 ^ (2 : ℕ)) := by
          rw [div_pow]
      _ = (((L3 : ℝ) / 2) / σ2 ^ (2 : ℕ)) * ‖∇ f x‖ ^ (2 : ℕ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
  have hL3_nonneg : 0 ≤ (L3 : ℝ) := L3.2
  have hσ2sq_pos : 0 < σ2 ^ (2 : ℕ) := by
    positivity
  have hcoeff :
      (((L3 : ℝ) / 2) / σ2 ^ (2 : ℕ)) ≤ (4 * (L3 : ℝ) / σ2 ^ (2 : ℕ)) := by
    -- The direct Newton remainder estimate is stronger than the textbook coefficient.
    rw [div_le_div_iff_of_pos_right hσ2sq_pos]
    linarith only [hL3_nonneg]
  -- The estimate from the Taylor remainder holds throughout the space.
  exact hstrong.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

end StrongConvexOn
