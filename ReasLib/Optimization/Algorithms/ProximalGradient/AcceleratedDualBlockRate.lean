/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Duality.DualBlockReduction
public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedDualRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal error bound for accelerated two-block dual proximal gradient

Absorb the first nonsmooth term into the strongly convex primal term and apply accelerated
dual proximal gradient to the remaining block. The lemmas identify the reduced dual
maximization gap with the gap for a composite minimization problem whose smooth term is
real-valued. The dual gap estimate gives an inverse-square bound on the squared distance
from the recovered primal points to the primal optimum, with constant determined by the
strong convexity modulus and the initial distance to the optimal second dual block.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

universe u

noncomputable section

open scoped Gradient
open InnerProductSpace (toDualMap)

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (σ : PosReal) (f g1 g2 : E → EReal)

/-- The reduced dual-gap bound with parameter `1 / σ` yields the corresponding
primal squared-distance estimate for the argmax selections. -/
private lemma fastReducedPrimalSqdist_le_of_dualGapRate
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (y0 : E) (x y : ℕ → E)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (y k))
    (xStar : E)
    (hxStarRed : IsMinOn ((f + g1) + (g2 ∘ (LinearMap.id : E →ₗ[ℝ] E))) Set.univ xStar)
    (yStar : E)
    (k : ℕ)
    (hgapRate :
      dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) -
        dual_based_proximal_gradient_lagrange_dual_objective_primal
          (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k) ≤
        ((2 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ) /
            ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal)) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      4 * ‖y0 - yStar‖ ^ (2 : ℕ) /
        (((σ : ℝ) ^ (2 : ℕ)) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
  have hhalf_gap :
      ((((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) -
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k) := by
    -- Compare the squared primal distance at the current iterate with the reduced dual gap.
    simpa [Function.comp, Pi.add_apply, LinearMap.id_apply] using
      (half_sigma_sqdist_le_dual_gap_of_primal_argmax
        (f + g1)
        g2
        (LinearMap.id : E →ₗ[ℝ] E)
        σ
        hRed
        (y k)
        (x k)
        xStar
        (hx k)
        hxStarRed)
  have hbound_ereal :
      ((((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        ((2 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ) /
            ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) :=
    le_trans hhalf_gap hgapRate
  have hbound_real :
      ((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) ≤
        2 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ) /
          ((k + 1 : ℝ) ^ (2 : ℕ)) := by
    exact EReal.coe_le_coe_iff.mp hbound_ereal
  have hσ_pos : 0 < (σ : ℝ) := σ.2
  have hden_pos : 0 < ((k + 1 : ℝ) ^ (2 : ℕ)) := by
    positivity
  have hmul :
      (((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ)) *
          ((k + 1 : ℝ) ^ (2 : ℕ)) ≤
        2 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    -- Clear the positive denominator `(k + 1)^2`.
    exact (le_div_iff₀ hden_pos).mp hbound_real
  have hscaled :
      (σ : ℝ) * ‖x k - xStar‖ ^ (2 : ℕ) * ((k + 1 : ℝ) ^ (2 : ℕ)) ≤
        4 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    -- Normalize the factor `(σ / 2)` on the left.
    nlinarith
  have hσ0 : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
  have hscaled' :
      ((σ : ℝ) ^ (2 : ℕ)) * ‖x k - xStar‖ ^ (2 : ℕ) * ((k + 1 : ℝ) ^ (2 : ℕ)) ≤
        4 * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    have hmulσ :
        (σ : ℝ) * ((σ : ℝ) * ‖x k - xStar‖ ^ (2 : ℕ) * ((k + 1 : ℝ) ^ (2 : ℕ))) ≤
          (σ : ℝ) * (4 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hscaled hσ_pos.le
    calc
      ((σ : ℝ) ^ (2 : ℕ)) * ‖x k - xStar‖ ^ (2 : ℕ) * ((k + 1 : ℝ) ^ (2 : ℕ))
          = (σ : ℝ) * ((σ : ℝ) * ‖x k - xStar‖ ^ (2 : ℕ) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
              ring
      _ ≤ (σ : ℝ) * (4 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ)) := hmulσ
      _ = 4 * ‖y0 - yStar‖ ^ (2 : ℕ) := by
            field_simp [hσ0]
  have htotal_pos :
      0 < ((σ : ℝ) ^ (2 : ℕ)) * ((k + 1 : ℝ) ^ (2 : ℕ)) := by
    positivity
  -- Cancel the positive denominator to recover the reduced primal-distance estimate.
  exact
    (le_div_iff₀ htotal_pos).2 <| by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hscaled'

/-- The reduced dual smooth term is finite at every dual point. -/
private lemma reducedDualMinimizationViewSmoothTerm_finite
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (z : E) :
    (dual_based_proximal_gradient_dual_F_term
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (toDualMap ℝ E z)) ≠ ⊥ ∧ (dual_based_proximal_gradient_dual_F_term
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (toDualMap ℝ E z)) < ⊤ := by
  -- The reduced smooth term is a conjugate of a strongly convex function.
  simpa [LinearMap.adjoint_id] using
    (dual_based_proximal_gradient_dual_F_primal_finite_valued
      σ (f + g1) (LinearMap.id : E →ₗ[ℝ] E))
      hRed.toIsProperExtendedRealFunction
      hRed.f_closed
      hRed.f_strongly_convex
      z

/-- Coercing the finite reduced smooth term to `ℝ` and back recovers
its original value. -/
private lemma reducedDualMinimizationViewSmoothTerm_coeToReal
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (z : E) :
    ((((dual_based_proximal_gradient_dual_F_term
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (toDualMap ℝ E z))).toReal : ℝ) : EReal) = (dual_based_proximal_gradient_dual_F_term
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (toDualMap ℝ E z)) := by
  have hz :=
    reducedDualMinimizationViewSmoothTerm_finite
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      hRed
      z
  -- Finiteness of the reduced smooth term justifies the `toReal`/`coe` round-trip.
  exact EReal.coe_toReal (lt_top_iff_ne_top.mp hz.2) hz.1

/-- Replacing the reduced smooth term by its real lift does not change
the minimization-view objective. -/
private lemma reducedDualMinimizationViewObjective_eq_realLift
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ) :
    ((Function.toEReal fun z : E ↦ (dual_based_proximal_gradient_dual_F_term
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)).toReal) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) =
      ((fun z : E ↦ dual_based_proximal_gradient_dual_F_term (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) := by
  funext z
  -- Pointwise, only the smooth term changes, and that change is exactly the finite-value coercion.
  simpa [Function.toEReal] using
    congrArg
      (fun t : EReal ↦ t + (dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z)))
      (reducedDualMinimizationViewSmoothTerm_coeToReal
        (σ := σ)
        (f := f)
        (g1 := g1)
        (g2 := g2)
        hRed
        z)

/-- The reduced dual optimum is finite above once an optimal witness is
fixed. -/
private lemma reducedDualProblemValue_ne_top_of_optimal
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (yStar : E)
    (hqStar : dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) :
    (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) ≠ ⊤ := by
  -- Evaluate the reduced optimal witness itself to rule out `+∞`.
  rw [← hqStar]
  exact
    dualObjective_ne_top
      (f := f + g1)
      (g := g2)
      (LinearMap.id : E →ₗ[ℝ] E)
      σ
      hRed.toIsProperExtendedRealFunction
      hRed.f_closed
      hRed.f_strongly_convex
      hRed.g_proper
      hRed.g_convex
      yStar

/-- The reduced dual problem value is finite below. -/
private lemma reducedDualProblemValue_ne_bot
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ) :
    (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) ≠ ⊥ := by
  rcases
      exists_dualObjective_ne_bot
        (f := f + g1)
        (g := g2)
        (LinearMap.id : E →ₗ[ℝ] E)
        σ
        hRed.toIsProperExtendedRealFunction
        hRed.f_closed
        hRed.f_strongly_convex
        hRed.g_proper
        hRed.g_convex with
    ⟨yBar, hyBar⟩
  have hyBar_le : (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) yBar ≤ (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) :=
    dualObjective_le_dualProblemValue
      (f := f + g1)
      (g := g2)
      (LinearMap.id : E →ₗ[ℝ] E)
      yBar
  intro hqRedOpt_bot
  rw [hqRedOpt_bot] at hyBar_le
  exact hyBar (le_bot_iff.mp hyBar_le)

/-- Coercing the finite reduced dual optimum to `ℝ` and back gives the
displayed negative optimal value in the minimization view. -/
private lemma reducedNegToRealDualProblemValue_eq
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (yStar : E)
    (hqStar : dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) :
    (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value
        (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) : ℝ)) : EReal) = -(dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) := by
  have hqRedOpt_ne_top :=
    reducedDualProblemValue_ne_top_of_optimal (σ := σ) (f := f) (g1 := g1) (g2 := g2)
      hRed yStar hqStar
  have hqRedOpt_ne_bot :=
    reducedDualProblemValue_ne_bot (σ := σ) (f := f) (g1 := g1) (g2 := g2) hRed
  -- Coerce the finite reduced optimal value to `ℝ`, then negate the resulting equality.
  simpa using congrArg Neg.neg (EReal.coe_toReal hqRedOpt_ne_top hqRedOpt_ne_bot)

/-- At an attained reduced dual optimum, the maximization gap equals the
gap of the negated composite objective. -/
private lemma reducedDualObjectiveGap_eq_compositeGap
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (y : ℕ → E)
    (yStar : E)
    (hqStar : dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E))
    (k : ℕ) :
    dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) -
      dual_based_proximal_gradient_lagrange_dual_objective_primal
        (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k) =
      ((fun z : E ↦ dual_based_proximal_gradient_dual_F_term (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) (y k) -
        (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value
            (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) : ℝ)) : EReal) := by
  have hneg_qRedOpt_coe :=
    reducedNegToRealDualProblemValue_eq
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      hRed
      yStar
      hqStar
  -- Negate the dual objective and simplify the resulting subtraction.
  have hcomposite : ((fun z : E ↦ dual_based_proximal_gradient_dual_F_term (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) (y k) = -(dual_based_proximal_gradient_lagrange_dual_objective_primal
        (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k)) := by
    simpa only [Pi.add_apply] using
      dualCompositeObjective_eq_negDualObjective
        (f := f + g1)
        (g := g2)
        (LinearMap.id : E →ₗ[ℝ] E)
        σ
        hRed.toIsProperExtendedRealFunction
        hRed.f_closed
        hRed.f_strongly_convex
        hRed.g_proper
        hRed.g_convex
        (y k)
  rw [hcomposite, hneg_qRedOpt_coe]
  simp [sub_eq_add_neg, add_comm]

/-- Any reduced minimization-view composite-gap bound immediately
yields the displayed reduced dual-gap bound. -/
private lemma reducedDualObjectiveGapLe_ofCompositeGapLe
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (y : ℕ → E)
    (yStar : E)
    (hqStar : dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E))
    (k : ℕ)
    {rhs : EReal}
    (hgap :
      ((fun z : E ↦ dual_based_proximal_gradient_dual_F_term (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) (y k) -
          (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value
              (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) : ℝ)) : EReal) ≤ rhs) :
    dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) -
      dual_based_proximal_gradient_lagrange_dual_objective_primal
        (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k) ≤ rhs := by
  rw [reducedDualObjectiveGap_eq_compositeGap
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      hRed
      y
      yStar
      hqStar
      k]
  exact hgap

/-- A gap bound for the real lift of the smooth term also bounds the gap
for the original extended-real composite objective. -/
private lemma reducedCompositeGapLe_ofRealLiftGapLe
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    (y : ℕ → E)
    (k : ℕ)
    {rhs : EReal}
    (hgap :
      (((Function.toEReal fun z : E ↦ (dual_based_proximal_gradient_dual_F_term
        (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)).toReal) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) (y k)) -
        (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value
            (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) : ℝ)) : EReal) ≤ rhs) :
    ((fun z : E ↦ dual_based_proximal_gradient_dual_F_term (f + g1) (LinearMap.id : E →ₗ[ℝ] E)
        (toDualMap ℝ E z)) +
      (fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (toDualMap ℝ E z))) (y k) -
        (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value
            (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) : ℝ)) : EReal) ≤ rhs := by
  -- Rewrite only the objective surface; the rate bound itself is unchanged.
  rw [← reducedDualMinimizationViewObjective_eq_realLift
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      hRed]
  exact hgap

/-- The reduced primal `y`-step at the conjugate gradient is a reduced dual step with
the same extrapolated point and identity stepsize. -/
private lemma reducedDualTrajectoryDualStep_ofPrimalStep
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    {y w : ℕ → E} {k : ℕ}
    (hy_step :
      y (k + 1) ∈
        dual_proximal_gradient_primal_y_step
          g2
          (LinearMap.id : E →ₗ[ℝ] E)
          (∇ (fun z : E ↦ (conjugate_function_primal (f + g1) z).toReal) (w k))
          (w k)
          (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ : PosReal)) :
    y (k + 1) ∈
      dual_based_proximal_gradient_dual_step
        (fun z : E ↦ conjugate_function_primal g2 (-z))
        (fun z ↦ ∇ (fun z' : E ↦ (conjugate_function_primal (f + g1) z').toReal) z)
        (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ : PosReal)
        (w k) := by
  -- Apply the zero-shift equivalence to the identity coupling map.
  simpa using
    (dualBasedDualStep_iff_memDualPrimalYStepZeroShift
      (f := f + g1)
      (g := g2)
      (LinearMap.id : E →ₗ[ℝ] E)
      hRed
      (y (k + 1))
      (w k)
      (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ : PosReal)).2
      (by simpa [LinearMap.adjoint_id] using hy_step)

/-- Every reduced primal-trajectory dual step is the canonical reduced
dual step at the same extrapolated point. -/
private lemma reducedFastDualTrajectory_dualStep
    (hRed : IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ)
    {y0 : E} {u : ℕ → E} {y w : ℕ → E} {t : ℕ → ℝ}
    (htraj : IsFastDualProximalGradientPrimalTrajectory (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ
      (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ) y0 u y w t)
    (k : ℕ) :
    y (k + 1) ∈
      dual_based_proximal_gradient_dual_step
        (fun z : E ↦ conjugate_function_primal g2 (-z))
        (fun z ↦ ∇ (fun z' : E ↦ (conjugate_function_primal (f + g1) z').toReal) z)
        (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ : PosReal)
        (w k) := by
  have huk_eq :
      u k = ∇ (fun z : E ↦ (conjugate_function_primal (f + g1) z).toReal) (w k) := by
    -- Rewrite the stored reduced argmax point to the canonical conjugate-gradient owner.
    simpa [LinearMap.adjoint_id] using
      dualPrimalArgmax_eqConjugateGradient
        (f := f + g1)
        (g := g2)
        (LinearMap.id : E →ₗ[ℝ] E)
        hRed
        (htraj.primal_step k)
  have hy_step :
      y (k + 1) ∈
        dual_proximal_gradient_primal_y_step
          g2
          (LinearMap.id : E →ₗ[ℝ] E)
          (∇ (fun z : E ↦ (conjugate_function_primal (f + g1) z).toReal) (w k))
          (w k)
          (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ : PosReal) := by
    -- The primal trajectory already stores the correct reduced `y`-step after that rewrite.
    simpa [huk_eq] using htraj.dual_step k
  exact
    reducedDualTrajectoryDualStep_ofPrimalStep
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      hRed
      hy_step

/-- In a two-block dual proximal-gradient problem, consider an accelerated primal
trajectory for the reduced problem with primal term `f + g₁`, second term `g₂`,
and the identity map. If `x^k` is chosen from
`argmax_x {⟪x, y^k⟫ - f(x) - g₁(x)}` for each current dual iterate `y^k`, then for any optimal
two-block dual solution `y* = (y₁*, y₂*) ∈ Λ*(f, ![g₁, g₂])` and any associated reduced primal
argmax point `x* ∈ argmax_x {⟪x, y₂*⟫ - f(x) - g₁(x)}`, every positive iterate satisfies
`‖x^k - x*‖² ≤ 4 ‖y^0 - y₂*‖² / (σ² (k + 1)²)`. -/
public theorem accelerated_dual_block_proximal_gradient_primal_sqdist_le
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y0 : E) (u x : ℕ → E) (y w : ℕ → E) (t : ℕ → ℝ)
    (htraj : IsFastDualProximalGradientPrimalTrajectory (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ
      (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ) y0 u y w t)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (y k))
    (yStar : Fin 2 → E)
    (hyStar : yStar ∈ Λ*(f, ![g1, g2]))
    (xStar : E)
    (hxStar : xStar ∈ dual_proximal_gradient_primal_x_argmax
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (yStar 1))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      4 * ‖y0 - yStar 1‖ ^ (2 : ℕ) /
        (((σ : ℝ) ^ (2 : ℕ)) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
  have hRed :=
    IsDualBlockProximalGradientProblem.toReducedProblem
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
  have hxStarMin : IsMinOn ((f + g1) + g2) Set.univ xStar :=
    isMinOn_of_mem_reduced_argmax_of_mem_optimal_set
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
      hyStar
      hxStar
  have hxStarRed : IsMinOn ((f + g1) + (g2 ∘ (LinearMap.id : E →ₗ[ℝ] E))) Set.univ xStar := by
    -- Evaluate the coupling term at the identity map.
    simpa [Function.comp, Pi.add_apply, LinearMap.id_apply] using hxStarMin
  have hqStar :
      dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (yStar 1) =
          dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) :=
    reduced_dual_eq_problem_value_of_mem_optimal_set
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
      hyStar
  have hgapDual :
      dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) -
        dual_based_proximal_gradient_lagrange_dual_objective_primal
          (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k) ≤
        ((2 * ((σ : ℝ)⁻¹) * ‖y0 - yStar 1‖ ^ (2 : ℕ) /
            ((k + 1 : ℝ) ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
    -- Specialize the accelerated dual-gap estimate to the identity stepsize.
    have hgapDual' :
        dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) -
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (y k) ≤
          ((2 * ((dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ : PosReal) : ℝ) * ‖y0 - yStar 1‖ ^ (2 : ℕ) /
              ((k + 1 : ℝ) ^ (2 : ℕ) : ℝ) : ℝ) : EReal) :=
      fast_dual_proximal_gradient_dual_objective_gap_le
        (f + g1)
        g2
        (LinearMap.id : E →ₗ[ℝ] E)
        σ
        (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ)
        hRed
        y0
        u
        y
        w
        t
        htraj
        (yStar 1)
        hqStar
        k
        hk
    simpa [dual_based_proximal_gradient_identity_stepsize_parameter] using
      hgapDual'
  exact
    fastReducedPrimalSqdist_le_of_dualGapRate
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      hRed
      y0
      x
      y
      hx
      xStar
      hxStarRed
      (yStar 1)
      k
      hgapDual
