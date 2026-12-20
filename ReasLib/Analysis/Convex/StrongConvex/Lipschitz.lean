/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
public import Mathlib.Topology.MetricSpace.Lipschitz
import ReasLib.Analysis.Normed.QuadraticBounds

/-!
# Distance to a minimizer of a Lipschitz strongly convex function

For a function that is `μ`-strongly convex and `M`-Lipschitz on a set, with
`μ > 0`, every point in the set lies within distance `2 * M / μ` of any
minimizer in the set. Quadratic growth bounds the objective gap below and
Lipschitz continuity bounds it above. The module also gives the whole-space
version for a globally Lipschitz function.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 3.
-/

public section

namespace StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is `μ`-strongly convex with `μ > 0` and `M`-Lipschitz on `Q`, then every
`x₀ ∈ Q` lies within distance `2 * M / μ` of any minimizer `xStar ∈ Q`. -/
-- Quadratic growth at the minimizer supplies the lower gap bound.
-- The one-sided Lipschitz estimate supplies the upper gap bound.
theorem norm_sub_le_two_mul_div_of_lipschitzOnWith
    {Q : Set E} {f : E → ℝ} {μ : ℝ} {M : NNReal} {x₀ xStar : E}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hLip : LipschitzOnWith M f Q)
    (hxStar_mem : xStar ∈ Q) (hxStar : IsMinOn f Q xStar)
    (hx₀ : x₀ ∈ Q) :
    ‖x₀ - xStar‖ ≤ 2 * (M : ℝ) / μ := by
  have hquad : (μ / 2) * ‖x₀ - xStar‖ ^ (2 : ℕ) ≤ f x₀ - f xStar := by
    apply (le_sub_iff_add_le).2
    simpa [add_comm] using hf.quadratic_growth_of_isMinOn_of_mem hxStar_mem hxStar x₀ hx₀
  have hLip' : f x₀ - f xStar ≤ (M : ℝ) * ‖x₀ - xStar‖ := by
    apply (sub_le_iff_le_add).2
    simpa [dist_eq_norm_sub, add_comm] using hLip.le_add_mul hx₀ hxStar_mem
  exact norm_sub_le_two_mul_div_of_growth_bounds hμ M.2 hquad hLip'

/-- A positive strong-convexity modulus `μ` and a Lipschitz constant `M` on `Q` bound the
distance from each point of `Q` to a minimizer in `Q` by `2 * M / μ`. -/
theorem norm_sub_le_two_mul_lipschitzOnWith_div_of_isMinOn_of_mem
    {Q : Set E} {f : E → ℝ} {μ : ℝ} {M : NNReal} {x₀ xStar : E}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hLip : LipschitzOnWith M f Q)
    (hxStar_mem : xStar ∈ Q) (hxStar : IsMinOn f Q xStar)
    (hx₀ : x₀ ∈ Q) :
    ‖x₀ - xStar‖ ≤ 2 * (M : ℝ) / μ :=
  hf.norm_sub_le_two_mul_div_of_lipschitzOnWith hμ hLip hxStar_mem hxStar hx₀

/-- If `f` is globally `μ`-strongly convex with `μ > 0` and globally `M`-Lipschitz,
then every point is within distance `2 * M / μ` of any global minimizer. -/
theorem norm_sub_le_two_mul_div_of_lipschitzWith
    {f : E → ℝ} {μ : ℝ} {M : NNReal} {xStar : E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hLip : LipschitzWith M f) (hxStar : IsMinOn f Set.univ xStar)
    (x₀ : E) :
    ‖x₀ - xStar‖ ≤ 2 * (M : ℝ) / μ :=
  hf.norm_sub_le_two_mul_div_of_lipschitzOnWith
    hμ hLip.lipschitzOnWith (Set.mem_univ xStar) hxStar (Set.mem_univ x₀)

end StrongConvexOn
