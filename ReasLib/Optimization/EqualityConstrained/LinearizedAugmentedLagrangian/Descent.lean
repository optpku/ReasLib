module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Run
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped InnerProductSpace LALM NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

variable {ρ β Δ Λ : ℝ}

/-- A segment in the regularity region gives the quadratic
upper Taylor estimate for the objective. -/
private lemma objectiveChange_le
    (h : EqualityConstrained.Regularity f c)
    (x y : EuclideanSpace ℝ (Fin n))
    (hsegment : segment ℝ x y ⊆ h.region) :
    f y - f x ≤
      ⟪gradient f x, y - x⟫_ℝ +
        (h.gradientLipschitz : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  -- Bound the signed Taylor remainder by its norm, then use the segment estimate.
  have hremainder := norm_sub_sub_fderiv_le f h.gradientLipschitz h.region x y
    (fun _ hz ↦ h.differentiableAt_objective hz) h.lipschitzOn_objectiveFDeriv hsegment
  have hsigned :
      f y - f x - fderiv ℝ f x (y - x) ≤
        ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
    simpa only [Real.norm_eq_abs] using
      (le_abs_self (f y - f x - fderiv ℝ f x (y - x)))
  rw [← inner_gradient_left] at hremainder hsigned
  linarith

/-- Model optimality gives the exact change of the
linearized augmented-Lagrangian terms. -/
private lemma linearizedAugmentedLagrangianChange_eq
    (run : Run f c ρ β x₀ multiplier₀)
    (k : ℕ) :
    ⟪gradient f (run.point k), run.step k⟫_ℝ +
          ⟪run.multiplier k, fderiv ℝ c (run.point k) (run.step k)⟫_ℝ +
        (ρ / 2) *
          (‖c (run.point k) + fderiv ℝ c (run.point k) (run.step k)‖ ^ 2 -
            ‖c (run.point k)‖ ^ 2) =
      -β * ‖run.step k‖ ^ 2 -
        (ρ / 2) *
          ‖fderiv ℝ c (run.point k) (run.step k)‖ ^ 2 := by
  -- Pair the exact vector optimality equation with the step.
  have hoptimal := congrArg (fun v ↦ ⟪v, run.step k⟫_ℝ) (run.optimality k)
  simp only [EqualityConstrained.constraintGradient_def, inner_add_left, inner_sub_left,
    inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at hoptimal
  -- Expanding the penalty square turns the paired equation into the claimed identity.
  rw [norm_add_sq_real]
  nlinarith only [hoptimal]

/-- The true constraint value is its linearized value plus
the stored nonlinear error. -/
private lemma constraintValue_eq_linearization_add_error
    (run : Run f c ρ β x₀ multiplier₀)
    (k : ℕ) :
    c (run.point (k + 1)) =
      c (run.point k) + fderiv ℝ c (run.point k) (run.step k) + run.error k := by
  -- Rearrange the definition of the stored linearization error.
  rw [run.error_def]
  module

/-- An augmented-Lagrangian difference splits into its
linearized part, objective remainder, and constraint remainder. -/
private lemma augmentedLagrangianChange_eq_linearized
    (run : Run f c ρ β x₀ multiplier₀)
    (k : ℕ) :
    ℒ[f, c; ρ](run.point (k + 1), run.multiplier k) -
        ℒ[f, c; ρ](run.point k, run.multiplier k) =
      (f (run.point (k + 1)) - f (run.point k)) +
        ⟪run.multiplier k, fderiv ℝ c (run.point k) (run.step k)⟫_ℝ +
        (ρ / 2) *
          (‖c (run.point k) + fderiv ℝ c (run.point k) (run.step k)‖ ^ 2 -
            ‖c (run.point k)‖ ^ 2) +
        ⟪run.multiplier k + ρ •
            (c (run.point k) + fderiv ℝ c (run.point k) (run.step k)),
          run.error k⟫_ℝ +
        (ρ / 2) * ‖run.error k‖ ^ 2 := by
  -- Substitute the stable linearization-error interface and expand one norm square.
  rw [augmentedLagrangian_def, augmentedLagrangian_def,
    constraintValue_eq_linearization_add_error run k, norm_add_sq_real _ (run.error k)]
  simp only [inner_add_right, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial]
  ring

/-- The constraint linearization error contributes at most
a quadratic bound determined by the step radius and effective-multiplier bound. -/
private lemma constraintRemainderContribution_le
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀)
    (k : ℕ)
    (hsegment : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hstep : ‖run.step k‖ ≤ Δ)
    (heffective :
      ‖run.multiplier k + ρ • c (run.point k)‖ ≤
        3 * Λ) :
    ⟪run.multiplier k + ρ •
          (c (run.point k) + fderiv ℝ c (run.point k) (run.step k)),
        run.error k⟫_ℝ +
        (ρ / 2) * ‖run.error k‖ ^ 2 ≤
      (linearizationConstant h *
          (3 * Λ +
            ρ * h.constraintGradientBound * Δ) +
        (ρ / 2) * linearizationConstant h ^ 2 * Δ ^ 2) *
          ‖run.step k‖ ^ 2 := by
  -- On the segment, the derivative norm is controlled through its adjoint.
  have hx : run.point k ∈ h.region :=
    hsegment (left_mem_segment ℝ _ _)
  have hderivativeNorm :
      ‖fderiv ℝ c (run.point k)‖ ≤ h.constraintGradientBound := by
    rw [← ContinuousLinearMap.adjoint.norm_map (fderiv ℝ c (run.point k))]
    simpa only [EqualityConstrained.constraintGradient_def] using
      h.norm_constraintGradient_le (run.point k) hx
  have hlinearizedStep :
      ‖fderiv ℝ c (run.point k) (run.step k)‖ ≤
        h.constraintGradientBound * ‖run.step k‖ := by
    calc
      ‖fderiv ℝ c (run.point k) (run.step k)‖ ≤
          ‖fderiv ℝ c (run.point k)‖ * ‖run.step k‖ :=
        (fderiv ℝ c (run.point k)).le_opNorm (run.step k)
      _ ≤ h.constraintGradientBound * ‖run.step k‖ :=
        mul_le_mul_of_nonneg_right hderivativeNorm (norm_nonneg _)
  -- Add the derivative increment to the effective-multiplier bound.
  have heffectiveLinearized :
      ‖run.multiplier k + ρ •
          (c (run.point k) + fderiv ℝ c (run.point k) (run.step k))‖ ≤
        3 * Λ +
          ρ * h.constraintGradientBound * Δ := by
    have hdecomposition :
        run.multiplier k + ρ •
            (c (run.point k) + fderiv ℝ c (run.point k) (run.step k)) =
          (run.multiplier k + ρ • c (run.point k)) +
            ρ •
              fderiv ℝ c (run.point k) (run.step k) := by
      module
    rw [hdecomposition]
    calc
      ‖(run.multiplier k + ρ • c (run.point k)) +
          ρ •
            fderiv ℝ c (run.point k) (run.step k)‖ ≤
          ‖run.multiplier k + ρ • c (run.point k)‖ +
            ‖ρ •
              fderiv ℝ c (run.point k) (run.step k)‖ := norm_add_le _ _
      _ ≤ 3 * Λ +
          ρ * (h.constraintGradientBound * ‖run.step k‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
        exact add_le_add heffective
          (mul_le_mul_of_nonneg_left hlinearizedStep run.rho_pos.le)
      _ ≤ 3 * Λ +
          ρ * h.constraintGradientBound * Δ := by
        have hcoefficient :
            (0 : ℝ) ≤ ρ * h.constraintGradientBound :=
          mul_nonneg run.rho_pos.le (NNReal.coe_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hstep hcoefficient]
  -- The stored error estimate supplies the quadratic remainder scale.
  have herror := run.error_le h k hsegment
  have hlinearizedBoundNonneg :
      (0 : ℝ) ≤ 3 * Λ +
        ρ * h.constraintGradientBound * Δ :=
    (norm_nonneg _).trans heffectiveLinearized
  have hinnerContribution :
      ⟪run.multiplier k + ρ •
            (c (run.point k) + fderiv ℝ c (run.point k) (run.step k)),
          run.error k⟫_ℝ ≤
        linearizationConstant h *
          (3 * Λ +
            ρ * h.constraintGradientBound * Δ) *
              ‖run.step k‖ ^ 2 := by
    calc
      ⟪run.multiplier k + ρ •
            (c (run.point k) + fderiv ℝ c (run.point k) (run.step k)),
          run.error k⟫_ℝ ≤
          ‖run.multiplier k + ρ •
            (c (run.point k) + fderiv ℝ c (run.point k) (run.step k))‖ *
              ‖run.error k‖ := real_inner_le_norm _ _
      _ ≤ (3 * Λ +
            ρ * h.constraintGradientBound * Δ) *
          (linearizationConstant h * ‖run.step k‖ ^ 2) :=
        mul_le_mul heffectiveLinearized herror (norm_nonneg _) hlinearizedBoundNonneg
      _ = linearizationConstant h *
          (3 * Λ +
            ρ * h.constraintGradientBound * Δ) *
              ‖run.step k‖ ^ 2 := by ring
  -- Squaring the error estimate and the step-radius bound controls the penalty remainder.
  have hdeltaNonneg : (0 : ℝ) ≤ Δ := (norm_nonneg _).trans hstep
  have hstepSq :
      ‖run.step k‖ ^ 2 ≤ Δ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hdeltaNonneg).2 hstep
  have herrorSq :
      ‖run.error k‖ ^ 2 ≤
        linearizationConstant h ^ 2 * Δ ^ 2 * ‖run.step k‖ ^ 2 := by
    have herrorBoundNonneg :
        (0 : ℝ) ≤ linearizationConstant h * ‖run.step k‖ ^ 2 := by positivity
    have hsquaredError :
        ‖run.error k‖ ^ 2 ≤
          (linearizationConstant h * ‖run.step k‖ ^ 2) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) herrorBoundNonneg).2 herror
    calc
      ‖run.error k‖ ^ 2 ≤
          (linearizationConstant h * ‖run.step k‖ ^ 2) ^ 2 := hsquaredError
      _ = linearizationConstant h ^ 2 *
          ‖run.step k‖ ^ 2 * ‖run.step k‖ ^ 2 := by ring
      _ ≤ linearizationConstant h ^ 2 *
          Δ ^ 2 * ‖run.step k‖ ^ 2 := by
        gcongr
  have hpenaltyContribution :
      (ρ / 2) * ‖run.error k‖ ^ 2 ≤
        (ρ / 2) * linearizationConstant h ^ 2 * Δ ^ 2 *
          ‖run.step k‖ ^ 2 := by
    have hrhoHalf : (0 : ℝ) ≤ ρ / 2 := div_nonneg run.rho_pos.le (by norm_num)
    calc
      (ρ / 2) * ‖run.error k‖ ^ 2 ≤
          (ρ / 2) *
            (linearizationConstant h ^ 2 * Δ ^ 2 *
              ‖run.step k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left herrorSq hrhoHalf
      _ = (ρ / 2) * linearizationConstant h ^ 2 * Δ ^ 2 *
          ‖run.step k‖ ^ 2 := by ring
  -- Add the pairing and penalty estimates.
  nlinarith only [hinnerContribution, hpenaltyContribution]

/-- On a segment contained in the regularity region, a step-radius bound and an
effective-multiplier bound control the change in the augmented Lagrangian at a fixed
multiplier. The bound adds a quadratic Taylor remainder to the exact change in the
linearized model. -/
theorem augmentedLagrangianChange_le_of_bounds
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀)
    (k : ℕ)
    (hsegment : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hstep : ‖run.step k‖ ≤ Δ)
    (heffective : ‖run.multiplier k + ρ • c (run.point k)‖ ≤ 3 * Λ) :
    ℒ[f, c; ρ](run.point (k + 1), run.multiplier k) -
        ℒ[f, c; ρ](run.point k, run.multiplier k) ≤
      -β * ‖run.step k‖ ^ 2 -
        (ρ / 2) * ‖fderiv ℝ c (run.point k) (run.step k)‖ ^ 2 +
        ((h.gradientLipschitz : ℝ) / 2 + linearizationConstant h *
          (3 * Λ + ρ * h.constraintGradientBound * Δ) +
          (ρ / 2) * linearizationConstant h ^ 2 * Δ ^ 2) * ‖run.step k‖ ^ 2 := by
  -- The point update identifies the displacement in the objective Taylor bound.
  have hobjective :
      f (run.point (k + 1)) - f (run.point k) ≤
        ⟪gradient f (run.point k), run.step k⟫_ℝ +
          (h.gradientLipschitz : ℝ) / 2 * ‖run.step k‖ ^ 2 := by
    have htaylor := objectiveChange_le h (run.point k) (run.point (k + 1)) hsegment
    simpa only [run.point_succ k, add_sub_cancel_left] using htaylor
  have hconstraint := constraintRemainderContribution_le h run k hsegment hstep heffective
  have hlinearized := linearizedAugmentedLagrangianChange_eq run k
  -- Combine the exact model change with the objective and constraint remainders.
  rw [augmentedLagrangianChange_eq_linearized run k]
  nlinarith only [hobjective, hconstraint, hlinearized]

end LALM.Run

end
