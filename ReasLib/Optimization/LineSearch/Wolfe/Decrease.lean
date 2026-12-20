/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Profile
public import ReasLib.Optimization.LineSearch.Wolfe
public import ReasLib.Optimization.LineSearch.Wolfe.StepLowerBound
public import ReasLib.Optimization.LineSearch.GradientAngle
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Decrease bounds for weak Wolfe steps

A Lipschitz bound on the gradient controls the change in directional slope
between the endpoints of a trial step. For a descent direction, weak
Wolfe curvature then bounds the accepted length from below. Combining
this bound with Armijo sufficient decrease gives an objective decrease
proportional to the squared gradient norm and the squared cosine of the
angle between the direction and the negative gradient.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

namespace LineSearch.Wolfe

universe u

variable {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

private theorem norm_gradient_sub_le
    (D : Set Point) (f : Point → ℝ) (x d : Point) (α M : ℝ)
    (hx : x ∈ D) (htrial : x + α • d ∈ D) (hM : 0 < M)
    (hLip : LipschitzOnWith ⟨M, le_of_lt hM⟩ (gradient f) D) :
    ‖gradient f (x + α • d) - gradient f x‖ ≤ M * ‖α • d‖ := by
  simpa only [dist_eq_norm, add_sub_cancel_left] using!
    hLip.dist_le_mul (x + α • d) htrial x hx

/-- If both endpoints of a positive trial step lie in a set on which the gradient is
`M`-Lipschitz, the directional slope increase is at most `M * αk * ‖dk‖ ^ 2`. -/
theorem inner_gradient_sub_le_step_mul_norm_sq
    (D : Set Point) (f : Point → ℝ)
    (xk dk : Point) (αk M : ℝ)
    (hxk : xk ∈ D)
    (hxαk : xk + αk • dk ∈ D)
    (hM : 0 < M)
    (h_gradLipschitz : LipschitzOnWith ⟨M, le_of_lt hM⟩ (gradient f) D)
    (hαk : 0 < αk) :
    inner ℝ (gradient f (xk + αk • dk) - gradient f xk) dk ≤
      M * αk * ‖dk‖ ^ (2 : ℕ) := by
  have hsec := norm_gradient_sub_le D f xk dk αk M hxk hxαk hM h_gradLipschitz
  calc
    _ ≤ ‖gradient f (xk + αk • dk) - gradient f xk‖ * ‖dk‖ :=
      real_inner_le_norm _ _
    _ ≤ (M * ‖αk • dk‖) * ‖dk‖ :=
      mul_le_mul_of_nonneg_right hsec (norm_nonneg dk)
    _ = M * αk * ‖dk‖ ^ (2 : ℕ) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hαk, pow_two, mul_assoc]

/-- A weak Wolfe–Powell step along a strict descent direction is bounded below by
`((1 - σ) / M) * (-inner ℝ (gradient f xk) dk / ‖dk‖ ^ 2)` when both endpoints
lie in a set on which the gradient is `M`-Lipschitz and `M > 0`. -/
theorem step_lower_bound_of_powell
    (D : Set Point) (f : Point → ℝ)
    (xk dk : Point) (αk ρ σ M : ℝ)
    (hxk : xk ∈ D)
    (hxαk : xk + αk • dk ∈ D)
    (hM : 0 < M)
    (h_gradLipschitz : LipschitzOnWith ⟨M, le_of_lt hM⟩ (gradient f) D)
    (h_descent : inner ℝ (gradient f xk) dk < 0)
    (h_wolfe :
      WolfePowellCondition
        (profile f xk dk)
        (fun α ↦ inner ℝ (gradient f (xk + α • dk)) dk)
        ρ σ αk) :
    ((1 - σ) / M) * (-(inner ℝ (gradient f xk) dk) / ‖dk‖ ^ (2 : ℕ)) ≤ αk := by
  rcases wolfePowellCondition_iff.mp h_wolfe with ⟨hparams, hαk, _, hcurv⟩
  rcases wolfePowellParameters_iff.mp hparams with ⟨_, _, hσ⟩
  have hdk : dk ≠ 0 := by
    intro h
    simp [h] at h_descent
  have hcurv' : σ * inner ℝ (gradient f xk) dk ≤
      inner ℝ (gradient f (xk + αk • dk)) dk := by
    simpa only [zero_smul, add_zero] using hcurv
  have hscaled : σ * inner ℝ (gradient f xk) (αk • dk) ≤
      inner ℝ (gradient f (xk + αk • dk)) (αk • dk) := by
    simp only [real_inner_smul_right]
    rw [mul_left_comm σ αk]
    exact mul_le_mul_of_nonneg_left hcurv' hαk.le
  have hsec := norm_gradient_sub_le D f xk dk αk M hxk hxαk hM h_gradLipschitz
  simpa only [mul_div_mul_comm] using
    step_lower_bound_of_weak_curvature hσ hαk hM hdk hscaled hsec

/-- For a weak Wolfe–Powell step along a strict descent direction, the objective
decrease is at least `ρ * (1 - σ) / M` times the squared gradient norm times the
squared cosine of the angle with the negative gradient. Both endpoints must lie in
`D`, where the objective has a genuine gradient that is `M`-Lipschitz with `M > 0`. -/
theorem decrease_ge_gradient_norm_sq_mul_cos_sq
    (D : Set Point) (f : Point → ℝ)
    (xk dk : Point) (αk ρ σ M : ℝ)
    (hxk : xk ∈ D)
    (hxαk : xk + αk • dk ∈ D)
    (hM : 0 < M)
    (h_hasGradientOnD : ∀ y ∈ D, HasGradientAt f (gradient f y) y)
    (h_gradLipschitz : LipschitzOnWith ⟨M, le_of_lt hM⟩ (gradient f) D)
    (h_descent : inner ℝ (gradient f xk) dk < 0)
    (h_wolfe :
      WolfePowellCondition
        (profile f xk dk)
        (fun α ↦ inner ℝ (gradient f (xk + α • dk)) dk)
        ρ σ αk) :
    f xk - f (xk + αk • dk) ≥
      ((ρ * (1 - σ)) / M) * ‖gradient f xk‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle dk (-(gradient f xk)))) ^ (2 : ℕ) := by
  have _ : HasGradientAt f (gradient f xk) xk := h_hasGradientOnD xk hxk
  rcases wolfePowellCondition_iff.mp h_wolfe with ⟨hparams, _, h_armijo, _⟩
  rcases wolfePowellParameters_iff.mp hparams with ⟨hρ, _, _⟩
  have h_decrease : f (xk + αk • dk) ≤
      f xk + ρ * αk * inner ℝ (gradient f xk) dk := by
    simpa only [profile_zero, profile_apply, zero_smul, add_zero] using h_armijo
  have h_step :=
    step_lower_bound_of_powell D f xk dk αk ρ σ M hxk hxαk hM h_gradLipschitz h_descent h_wolfe
  have h_nonneg : 0 ≤ ρ * (-inner ℝ (gradient f xk) dk) :=
    mul_nonneg hρ.le (neg_nonneg.mpr h_descent.le)
  have h_scaled := mul_le_mul_of_nonneg_right h_step h_nonneg
  calc
    ((ρ * (1 - σ)) / M) * ‖gradient f xk‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle dk (-(gradient f xk)))) ^ (2 : ℕ) =
        ((ρ * (1 - σ)) / M) * (-(inner ℝ (gradient f xk) dk) / ‖dk‖) ^ (2 : ℕ) := by
      rw [sq_gradient_inner_div_norm_eq_norm_sq_mul_cos_sq, mul_assoc]
    _ = (((1 - σ) / M) * (-(inner ℝ (gradient f xk) dk) / ‖dk‖ ^ (2 : ℕ))) *
        (ρ * (-inner ℝ (gradient f xk) dk)) := by
      rw [div_pow]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ αk * (ρ * (-inner ℝ (gradient f xk) dk)) := h_scaled
    _ ≤ f xk - f (xk + αk • dk) := by linarith only [h_decrease]

end LineSearch.Wolfe
