/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Open balls and nonempty interior

A subset of a pseudometric space has nonempty interior exactly when it
contains an open ball of positive radius. The interior ball condition at a
specified radius requires that radius to be positive and that some open ball
of that radius be contained in the set.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 3.
-/

public section

namespace Metric

/-- A set in a pseudometric space has nonempty interior exactly when it contains an open ball
of strictly positive radius. -/
theorem exists_ball_subset_iff_interior_nonempty {E : Type*} [PseudoMetricSpace E] (S : Set E) :
    (∃ x : E, ∃ r > (0 : ℝ), Metric.ball x r ⊆ S) ↔ (interior S).Nonempty := by
  constructor
  · rintro ⟨xStar, ε, hε, hball⟩
    refine ⟨xStar, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    exact Metric.mem_nhds_iff.mpr ⟨ε, hε, hball⟩
  · rintro ⟨xStar, hxStar⟩
    rw [mem_interior_iff_mem_nhds] at hxStar
    rcases Metric.mem_nhds_iff.mp hxStar with ⟨ε, hε, hball⟩
    exact ⟨xStar, ε, hε, hball⟩

end Metric

namespace Set

variable {E : Type*} [PseudoMetricSpace E]

/-- A set `Q` in a pseudometric space satisfies the interior ball condition at radius `ρ`
if `ρ` is strictly positive and `Q` contains an open ball of radius `ρ`. -/
@[expose] def SatisfiesInteriorBallCondition (Q : Set E) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ xBar : E, Metric.ball xBar ρ ⊆ Q

namespace SatisfiesInteriorBallCondition

variable {Q : Set E} {ρ : ℝ}

/-- A set satisfying the interior ball condition at radius `ρ` has nonempty interior. -/
theorem interior_nonempty (hQ : Q.SatisfiesInteriorBallCondition ρ) :
    (interior Q).Nonempty := by
  rcases hQ with ⟨hρ, xBar, hball⟩
  exact (Metric.exists_ball_subset_iff_interior_nonempty Q).mp ⟨xBar, ρ, hρ, hball⟩

end SatisfiesInteriorBallCondition

end Set
