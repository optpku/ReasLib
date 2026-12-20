/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.DistancePotential
public import ReasLib.Analysis.InnerProductSpace.SquaredDistance
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.Calculus.LSmooth
import Mathlib.Tactic.Ring

/-! # Gradients and smoothness of distance potentials -/

@[expose] public section

noncomputable section

universe u

open Metric
open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [FiniteDimensional ℝ E]

section ProjectionGradient

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

-- Write the potential as `x ↦ ‖x‖² / 2 - (Metric.infDist x C)² / 2`. The gradients of these
-- terms are `x` and `x - projectionPoint C hC_nonempty hC_closed hC_convex x`, respectively;
-- subtracting gives the metric projection.
/-- In a finite-dimensional complete real inner product space, the distance potential
`x ↦ (‖x‖² - d_C(x)²) / 2` of a nonempty closed convex set has gradient witness equal to its
metric projection at every point. -/
theorem hasGradientAt_euclidean_distance_potential (x : E) :
    HasGradientAt (euclidean_distance_potential C)
      (projectionPoint C hC_nonempty hC_closed hC_convex x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad := (hasGradientAt_half_squared_norm_div_two x).hasFDerivAt
  have hdist :=
    (hasGradientAt_half_sq_infDist C hC_nonempty hC_closed hC_convex x).hasFDerivAt
  convert! hquad.sub hdist using 1
  · ext y
    simp [euclidean_distance_potential]
    ring
  · ext y
    simp [InnerProductSpace.toDual_apply_apply]

/-- In a finite-dimensional complete real inner product space, the gradient of the distance
potential of a nonempty closed convex set is its metric projection. -/
theorem gradient_euclidean_distance_potential_eq_metricProjection (x : E) :
    ∇ (euclidean_distance_potential C) x =
      projectionPoint C hC_nonempty hC_closed hC_convex x :=
  (hasGradientAt_euclidean_distance_potential C hC_nonempty hC_closed hC_convex x).gradient

private theorem euclidean_distance_potential_is_l_smooth_of_nonempty_closed
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    is_l_smooth_on (euclidean_distance_potential C) Set.univ 1 := by
  rw [is_l_smooth_on_iff_lipschitzOnWith_gradient]
  refine ⟨?_, ?_⟩
  · intro x _
    have hx :=
      hasGradientAt_euclidean_distance_potential C hC_nonempty hC_closed hC_convex x
    exact hx.differentiableAt
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro x _ y _
    rw [gradient_euclidean_distance_potential_eq_metricProjection
        C hC_nonempty hC_closed hC_convex x,
      gradient_euclidean_distance_potential_eq_metricProjection
        C hC_nonempty hC_closed hC_convex y]
    simpa [dist_eq_norm] using
      (metricProjection_nonexpansive C hC_nonempty hC_closed hC_convex).dist_le_mul x y

end ProjectionGradient

-- If `C = ∅`, its distance potential is the half squared norm, whose gradient is the identity.
-- Otherwise pass to `closure C`, which leaves `Metric.infDist` unchanged and is nonempty,
-- closed, and convex.
/-- In a finite-dimensional complete real inner product space, the distance potential of every
convex set is globally `1`-smooth. Nonemptiness and closedness are unnecessary: distance is
unchanged by closure, and the empty-set potential is the half squared norm. -/
theorem euclidean_distance_potential_is_l_smooth_on (C : Set E) (hC_convex : Convex ℝ C) :
    is_l_smooth_on (euclidean_distance_potential C) Set.univ 1 := by
  by_cases hC_nonempty : C.Nonempty
  · have hpot : euclidean_distance_potential (closure C) = euclidean_distance_potential C := by
      funext x
      simp [euclidean_distance_potential, Metric.infDist_closure]
    simpa [hpot] using
      euclidean_distance_potential_is_l_smooth_of_nonempty_closed
        (closure C) hC_nonempty.closure isClosed_closure hC_convex.closure
  · rw [Set.not_nonempty_iff_eq_empty.mp hC_nonempty, euclidean_distance_potential_empty]
    rw [is_l_smooth_on_iff_lipschitzOnWith_gradient]
    refine ⟨?_, ?_⟩
    · intro x _
      exact (hasGradientAt_half_squared_norm_div_two x).differentiableAt
    · rw [lipschitzOnWith_iff_norm_sub_le]
      intro x _ y _
      rw [(hasGradientAt_half_squared_norm_div_two x).gradient,
        (hasGradientAt_half_squared_norm_div_two y).gradient]
      simp

/-- In a finite-dimensional complete real inner product space, the gradient field of the distance
potential of a convex set satisfies the unit Lipschitz norm bound. -/
theorem norm_gradient_euclidean_distance_potential_sub_le
    (C : Set E) (hC_convex : Convex ℝ C) (x y : E) :
    ‖∇ (euclidean_distance_potential C) x - ∇ (euclidean_distance_potential C) y‖ ≤ ‖x - y‖ := by
  have hs := euclidean_distance_potential_is_l_smooth_on C hC_convex
  rw [is_l_smooth_on_iff_forall_norm_sub_le] at hs
  simpa using
    hs.2 x (by simp) y (by simp)

end
