/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Boundaries in metric spaces

A point belongs to the frontier of a set in a pseudometric space exactly when every
open ball of positive radius about it meets both the set and its complement. In a real
seminormed space the frontier of an open ball of positive radius is the corresponding
sphere. The equality induces a homeomorphism between the two subtypes.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 7.2.
* Terence Tao, *Analysis II*, Chapter 1, Section 1.2.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

namespace Metric

/-- A point lies in the frontier of a set exactly when every positive-radius open ball
around it meets both the set and its complement. -/
theorem mem_frontier_iff_ball_intersects {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ frontier A ↔
      ∀ δ > 0,
        (ball x δ ∩ A).Nonempty ∧ (ball x δ ∩ Aᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · intro hx δ hδ
    rcases Metric.mem_closure_iff.mp hx.1 δ hδ with ⟨y, hy, hxy⟩
    rcases Metric.mem_closure_iff.mp hx.2 δ hδ with ⟨z, hz, hxz⟩
    exact ⟨⟨y, mem_ball'.2 hxy, hy⟩, ⟨z, mem_ball'.2 hxz, hz⟩⟩
  · intro h
    constructor
    · apply Metric.mem_closure_iff.mpr
      intro δ hδ
      rcases (h δ hδ).1 with ⟨y, hy, hyA⟩
      exact ⟨y, hyA, mem_ball'.1 hy⟩
    · apply Metric.mem_closure_iff.mpr
      intro δ hδ
      rcases (h δ hδ).2 with ⟨y, hy, hyA⟩
      exact ⟨y, hyA, mem_ball'.1 hy⟩

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real seminormed space, the frontier of the open ball with center `x` and
positive radius `r` is the sphere with center `x` and radius `|r|`. -/
theorem frontier_ball_eq_sphere_abs (x : E) (r : ℝ) (hr : 0 < r) :
    frontier (ball x r) = sphere x |r| := by
  simpa [abs_of_pos hr] using frontier_ball x hr.ne'

/-- For `0 < r`, the equality of the open ball frontier and the sphere of radius `|r|`
at center `x` induces a homeomorphism by transport along that equality. -/
def frontierBallHomeomorphAbs (x : E) (r : ℝ) (hr : 0 < r) :
    frontier (ball x r) ≃ₜ sphere x |r| :=
  Homeomorph.setCongr (frontier_ball_eq_sphere_abs x r hr)

/-- On each point of the open ball frontier, the homeomorphism for `0 < r` acts by
`Homeomorph.setCongr` for the frontier equality with the sphere of radius `|r|`. -/
@[simp] theorem frontierBallHomeomorphAbs_apply {x : E} (r : ℝ) (hr : 0 < r)
    (z : frontier (ball x r)) :
    frontierBallHomeomorphAbs x r hr z =
      Homeomorph.setCongr (frontier_ball_eq_sphere_abs x r hr) z := by
  rfl

end Metric
