/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.WeakTopology
public import ReasLib.Topology.MetricSpace.Projection
import ReasLib.Analysis.InnerProductSpace.WeakSemicontinuity

/-!
# Best approximation from weakly closed sets

Every nonempty weakly closed subset of a real Hilbert space is proximinal.
For a given point, intersecting the set with a sufficiently large closed ball
centered at that point gives a nonempty weakly compact set. The distance is
weakly lower semicontinuous, so it attains a minimum on the intersection,
which is also a minimum on the original set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
-/

public section

universe u

namespace IsProximinalIn

/-- A point minimizing distance to `x` on the intersection of `C` with the closed
ball of radius `dist x z` also minimizes distance to `x` on `C`. -/
private lemma truncated_minimizer_le_all {X : Type u} [PseudoMetricSpace X]
    {C : Set X} {x z p : X}
    (hp : p ∈ C ∩ Metric.closedBall x (dist x z))
    (hmin : ∀ y ∈ C ∩ Metric.closedBall x (dist x z), dist x p ≤ dist x y) :
    ∀ y ∈ C, dist x p ≤ dist x y := by
  intro y hyC
  by_cases hyBall : y ∈ Metric.closedBall x (dist x z)
  · -- Inside the truncating ball we can invoke the local minimizing property directly.
    exact hmin y ⟨hyC, hyBall⟩
  · -- Outside the truncating ball, the radius bound on `p` gives the desired comparison.
    have hp_le : dist x p ≤ dist x z := by
      simpa [Metric.mem_closedBall, dist_comm] using hp.2
    have hy_gt : dist x z < dist x y := by
      have hyBall' : ¬ dist x y ≤ dist x z := by
        simpa [Metric.mem_closedBall, dist_comm] using hyBall
      exact lt_of_not_ge hyBall'
    exact le_trans hp_le hy_gt.le

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every nonempty weakly closed subset of a real Hilbert space is proximinal:
each point admits a best approximation in the set. -/
theorem of_nonempty_weaklyClosed {C : Set H} (hC : C.Nonempty)
    (hweak : IsClosed ((toWeakSpace ℝ H) '' C)) :
    IsProximinalIn C := by
  rw [isProximinalIn_iff_forall_exists_bestApproximation]
  intro x
  rcases hC with ⟨z, hzC⟩
  let D : Set H := C ∩ Metric.closedBall x (dist x z)
  have hzD : z ∈ D := by
    -- The chosen point `z ∈ C` lies in the truncating ball by construction.
    exact ⟨hzC, Metric.mem_closedBall.mpr (dist_comm z x).le⟩
  have hcompactD :
      IsCompact ((toWeakSpace ℝ H) '' D : Set (WeakSpace ℝ H)) := by
    -- The truncation is a weakly closed subset of the weakly compact image of the closed ball.
    -- Injectivity of the canonical weak equivalence lets its image commute with intersection.
    dsimp only [D]
    rw [Set.image_inter (toWeakSpace ℝ H).injective]
    exact (WeakSpace.isCompact_image_closedBall dist_nonneg).inter_left hweak
  have hdistD :
      LowerSemicontinuousOn
        (fun y : WeakSpace ℝ H ↦ dist x ((toWeakSpace ℝ H).symm y))
        ((toWeakSpace ℝ H) '' D) :=
    (WeakSpace.lowerSemicontinuous_dist x).lowerSemicontinuousOn _
  obtain ⟨w, hwD, hwmin⟩ :=
    hdistD.exists_isMinOn (Set.Nonempty.image _ ⟨z, hzD⟩) hcompactD
  rcases hwD with ⟨p, hpD, rfl⟩
  refine ⟨p, ?_⟩
  have hminD : ∀ y ∈ D, dist x p ≤ dist x y := by
    -- Pull the weak-space minimizer back to the original Hilbert space.
    intro y hyD
    have hyImage : toWeakSpace ℝ H y ∈ (toWeakSpace ℝ H) '' D := ⟨y, hyD, rfl⟩
    simpa only [LinearEquiv.symm_apply_apply] using isMinOn_iff.mp hwmin _ hyImage
  have hglobal : ∀ y ∈ C, dist x p ≤ dist x y := truncated_minimizer_le_all hpD hminD
  refine ⟨hpD.1, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hpD.1)⟩
  rw [Metric.le_infDist ⟨p, hpD.1⟩]
  intro y hy
  exact hglobal y hy

end IsProximinalIn
