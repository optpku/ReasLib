/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Angles between a search direction and the negative gradient

The cosine of this angle gives the normalized negative gradient pairing.
For a nonzero direction, the squared directional slope divided by the
squared direction norm equals the squared gradient norm times the squared
cosine. A positive margin from a right angle has positive sine.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

namespace LineSearch

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive margin `μ` between the angle of two vectors and `π / 2` has positive sine. -/
theorem sin_pos_of_angle_le_pi_div_two_sub (v w : E) {μ : ℝ} (hμ : 0 < μ)
    (h_angle : InnerProductGeometry.angle v w ≤ Real.pi / 2 - μ) :
    0 < Real.sin μ := by
  have hμ_le : μ ≤ Real.pi / 2 :=
    sub_nonneg.mp ((InnerProductGeometry.angle_nonneg v w).trans h_angle)
  exact Real.sin_pos_of_pos_of_lt_pi hμ
    (hμ_le.trans_lt (half_lt_self Real.pi_pos))

variable [CompleteSpace E]

/-- The cosine of the angle between the search direction and the negative gradient is
the negative inner product of the direction and the gradient, divided by the product
of their norms. -/
theorem cos_angle_neg_gradient (f : E → ℝ) (x d : E) :
    Real.cos (InnerProductGeometry.angle d (-gradient f x)) =
      -(inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖) := by
  simpa using InnerProductGeometry.cos_angle d (-gradient f x)

/-- The gradient norm times the cosine of the angle between the search direction and the
negative gradient equals the negative inner product of the gradient and direction divided
by the direction norm. -/
theorem norm_gradient_mul_cos_angle (f : E → ℝ) (x d : E) :
    ‖gradient f x‖ * Real.cos (InnerProductGeometry.angle d (-gradient f x)) =
      -(inner ℝ (gradient f x) d / ‖d‖) := by
  rw [cos_angle_neg_gradient]
  calc
    ‖gradient f x‖ * (-(inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖)) =
        -((‖gradient f x‖ * inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖)) := by
          rw [neg_div, mul_neg, ← mul_div_assoc]
    _ = -(inner ℝ d (gradient f x) / ‖d‖) := by
      by_cases hgrad : ‖gradient f x‖ = 0
      · have hgrad' : gradient f x = 0 := norm_eq_zero.mp hgrad
        simp [hgrad']
      · rw [div_mul_eq_div_div_swap, mul_div_cancel_left₀ _ hgrad]
    _ = -(inner ℝ (gradient f x) d / ‖d‖) := by rw [real_inner_comm]

/-- Squaring the normalized directional derivative gives the squared gradient norm
times the squared cosine of the angle between the direction and the negative gradient. -/
theorem sq_gradient_inner_div_norm_eq_norm_sq_mul_cos_sq (f : E → ℝ) (x d : E) :
    (-(inner ℝ (gradient f x) d) / ‖d‖) ^ (2 : ℕ) =
      ‖gradient f x‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle d (-gradient f x))) ^ (2 : ℕ) := by
  simpa only [neg_div, mul_pow] using
    (congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) (norm_gradient_mul_cos_angle f x d)).symm

end LineSearch
