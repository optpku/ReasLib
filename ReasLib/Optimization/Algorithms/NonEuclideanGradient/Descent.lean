/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Data.Real.Positive
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Sufficient decrease for a non-Euclidean gradient step

Scaling a primal counterpart of the derivative gives a step whose
derivative pairing is the negative squared dual norm divided by the
trial curvature `L`. The norm of the step is at most the dual norm
divided by `L`. Combining these estimates with the quadratic upper
bound for an `L_f`-smooth objective yields decrease of at least
`(L - L_f / 2) / L²` times the squared dual norm.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10
-/

@[expose] public section

noncomputable section

universe u


section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scaling of a primal counterpart evaluates under its functional as the negative scaled dual norm squared. -/
lemma scaled_primal_counterpart_pairing
    {a : E →L[ℝ] ℝ} {xDagger : E} (hDagger : xDagger ∈ primalCounterparts a) (L : PosReal) :
    a (-(‖a‖ / (L : ℝ)) • xDagger) = -((‖a‖ / (L : ℝ)) * ‖a‖) := by
  -- Expand the scalar action and use the norm-attainment identity from `primalCounterparts a`.
  calc
    a (-(‖a‖ / (L : ℝ)) • xDagger) = (-(‖a‖ / (L : ℝ))) * a xDagger := by
      simp
    _ = -((‖a‖ / (L : ℝ)) * ‖a‖) := by
      rw [apply_eq_norm_of_mem_primalCounterparts hDagger]
      ring

/-- The squared norm of a positively scaled primal counterpart is bounded by the squared scale. -/
lemma scaled_primal_counterpart_norm_sq_le
    {a : E →L[ℝ] ℝ} {xDagger : E} (hDagger : xDagger ∈ primalCounterparts a) (L : PosReal) :
    ‖-(‖a‖ / (L : ℝ)) • xDagger‖ ^ (2 : ℕ) ≤ (‖a‖ / (L : ℝ)) ^ (2 : ℕ) := by
  have hscale_nonneg : 0 ≤ ‖a‖ / (L : ℝ) := by
    exact div_nonneg (norm_nonneg _) L.2.le
  have hnorm :
      ‖-(‖a‖ / (L : ℝ)) • xDagger‖ ≤ ‖a‖ / (L : ℝ) := by
    calc
      ‖-(‖a‖ / (L : ℝ)) • xDagger‖ = (‖a‖ / (L : ℝ)) * ‖xDagger‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hscale_nonneg]
      _ ≤ (‖a‖ / (L : ℝ)) * 1 := by
        exact mul_le_mul_of_nonneg_left hDagger.1 hscale_nonneg
      _ = ‖a‖ / (L : ℝ) := by
        ring
  have hleft_nonneg : 0 ≤ ‖-(‖a‖ / (L : ℝ)) • xDagger‖ := norm_nonneg _
  have hright_nonneg : 0 ≤ ‖a‖ / (L : ℝ) := hscale_nonneg
  -- Square the norm bound to match the quadratic remainder term.
  nlinarith [hnorm, hleft_nonneg, hright_nonneg]

/-- A globally smooth objective decreases along a primal-counterpart step by the standard quadratic bound. -/
theorem non_euclidean_gradient_method_sufficient_decrease
    {f : E → ℝ} {Lf : NNReal} (hf : is_l_smooth_on f Set.univ Lf)
    (x : E) (L : PosReal) (xDagger : E)
    (hDagger : xDagger ∈ primalCounterparts (fderiv ℝ f x)) :
    f (x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger) ≤
      f x -
        (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ 2) *
          ‖fderiv ℝ f x‖ ^ 2 := by
  set a : E →L[ℝ] ℝ := fderiv ℝ f x
  set α : ℝ := ‖a‖ / (L : ℝ)
  set d : E := -α • xDagger
  have htrial : x + d = x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger := by
    simp [a, α, d, sub_eq_add_neg]
  have hdescent :
      f (x + d) ≤ f x + a d + ((Lf : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
    -- Apply the Banach-space descent lemma to the trial point `x + d`.
    simpa [a, d] using
      is_l_smooth_on_univ_fderiv_descent hf x (x + d)
  have hpair : a d = -((α : ℝ) * ‖a‖) := by
    -- The primal-counterpart equality identifies the linear term with `-α ‖a‖`.
    simpa [α, d] using scaled_primal_counterpart_pairing hDagger L
  have hnorm_sq : ‖d‖ ^ (2 : ℕ) ≤ α ^ (2 : ℕ) := by
    -- The unit-ball part of `primalCounterparts a` controls the norm of the step direction.
    simpa [α, d] using scaled_primal_counterpart_norm_sq_le hDagger L
  have hquad :
      ((Lf : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) ≤ ((Lf : ℝ) / 2) * α ^ (2 : ℕ) := by
    exact mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
  have hL_ne : (L : ℝ) ≠ 0 := by
    exact ne_of_gt L.2
  have hcoeff :
      f x + (-((α : ℝ) * ‖a‖) + ((Lf : ℝ) / 2) * α ^ (2 : ℕ)) =
        f x - (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ 2) * ‖a‖ ^ (2 : ℕ) := by
    -- Normalize the coefficient of `‖a‖²` to the textbook form.
    dsimp [α]
    field_simp [hL_ne]
    ring
  have hmain :
      f (x + d) ≤
        f x - (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ 2) * ‖a‖ ^ (2 : ℕ) := by
    calc
      f (x + d) ≤ f x + a d + ((Lf : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := hdescent
      _ = f x + (-((α : ℝ) * ‖a‖) + ((Lf : ℝ) / 2) * ‖d‖ ^ (2 : ℕ)) := by
            rw [hpair]
            ring
      _ ≤ f x + (-((α : ℝ) * ‖a‖) + ((Lf : ℝ) / 2) * α ^ (2 : ℕ)) := by
            linarith
      _ = f x - (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ 2) * ‖a‖ ^ (2 : ℕ) := hcoeff
  -- Rewrite the trial point and derivative norm back to the source-facing statement.
  simpa [a, htrial] using hmain


end
end
