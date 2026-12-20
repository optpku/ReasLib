/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.InnerProductSpace.WeightedSums
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Enclosing-ball primal and dual objectives

A primal candidate records a center and squared radius. Feasibility requires
the squared radius to dominate every squared distance to the center, which
expresses containment in the corresponding closed ball.

For a finite family in a real inner product space, the dual objective on
simplex weights is the weighted sum of squared norms minus the squared norm
of the barycenter. The weighted squared-distance identity bounds this dual
value by the squared radius of every feasible enclosing ball.
-/

public section

noncomputable section

namespace EnclosingBall

open scoped BigOperators NNReal

variable {ι E : Type*}

/-- A candidate enclosing ball is specified by a center and a real squared radius. -/
structure PrimalPoint (E : Type*) where
  center : E
  radiusSq : ℝ

/-- Convert a center and an ordinary nonnegative radius to a primal variable by storing the
square of the radius as a real number. -/
@[expose]
def PrimalPoint.ofRadius (center : E) (radius : ℝ≥0) : PrimalPoint E :=
  ⟨center, (radius : ℝ) ^ (2 : ℕ)⟩

/-- Converting an ordinary radius to a squared radius preserves the center. -/
@[simp] theorem PrimalPoint.ofRadius_center (center : E) (radius : ℝ≥0) :
    (PrimalPoint.ofRadius center radius).center = center :=
  rfl

/-- The squared-radius coordinate is the square of the ordinary radius coerced to `ℝ`. -/
@[simp] theorem PrimalPoint.ofRadius_radiusSq (center : E) (radius : ℝ≥0) :
    (PrimalPoint.ofRadius center radius).radiusSq = (radius : ℝ) ^ (2 : ℕ) :=
  rfl

/-- The primal objective of a candidate enclosing ball is its squared radius. -/
@[expose] def PrimalPoint.objective (z : PrimalPoint E) : ℝ :=
  z.radiusSq

/-- Evaluating the primal objective returns the squared radius. -/
@[simp] theorem PrimalPoint.objective_eq (z : PrimalPoint E) :
    z.objective = z.radiusSq :=
  rfl

/-- The feasible center and squared-radius pairs bound the squared distance to each point of
the indexed family. -/
@[expose] def feasibleSet [NormedAddCommGroup E] (x : ι → E) : Set (PrimalPoint E) :=
  {z | ∀ i, ‖x i - z.center‖ ^ 2 ≤ z.radiusSq}

/-- A pair is feasible exactly when its squared radius bounds the squared distance from its
center to every point of the family. -/
@[simp] theorem mem_feasibleSet [NormedAddCommGroup E] (x : ι → E) (z : PrimalPoint E) :
    z ∈ feasibleSet x ↔ ∀ i, ‖x i - z.center‖ ^ 2 ≤ z.radiusSq :=
  Iff.rfl

/-- For a nonempty indexed family, every feasible squared radius is nonnegative. -/
theorem radiusSq_nonneg_of_mem_feasibleSet [NormedAddCommGroup E] [Nonempty ι]
    {x : ι → E} {z : PrimalPoint E} (hz : z ∈ feasibleSet x) : 0 ≤ z.radiusSq := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (sq_nonneg _).trans ((mem_feasibleSet x z).1 hz i)

/-- For a nonnegative squared radius, feasibility is equivalent to containment of the whole
family in the closed ball with the given center and the square root radius. -/
theorem mem_feasibleSet_iff_forall_mem_closedBall [NormedAddCommGroup E]
    (x : ι → E) (z : PrimalPoint E) (hz0 : 0 ≤ z.radiusSq) :
    z ∈ feasibleSet x ↔ ∀ i, x i ∈ Metric.closedBall z.center (Real.sqrt z.radiusSq) := by
  simp only [mem_feasibleSet, Metric.mem_closedBall, dist_eq_norm]
  exact forall_congr' fun i ↦ (Real.le_sqrt (norm_nonneg (x i - z.center)) hz0).symm

/-- Each point of the family lies in the closed ball given by a feasible center and squared
radius. -/
theorem mem_closedBall_of_mem_feasibleSet [NormedAddCommGroup E]
    {x : ι → E} {z : PrimalPoint E} (hz : z ∈ feasibleSet x) (i : ι) :
    x i ∈ Metric.closedBall z.center (Real.sqrt z.radiusSq) := by
  have hz0 := (sq_nonneg _).trans ((mem_feasibleSet x z).1 hz i)
  exact (mem_feasibleSet_iff_forall_mem_closedBall x z hz0).1 hz i

/-- The dual barycenter is the finite weighted sum of the points for arbitrary real weights. -/
@[expose] def dualBarycenter [Fintype ι] [AddCommMonoid E] [SMul ℝ E]
    (x : ι → E) (w : ι → ℝ) : E :=
  ∑ i, w i • x i

/-- For simplex weights, whose sum is one, the dual barycenter equals the finite center of
mass. -/
theorem dualBarycenter_eq_centerMass [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (x : ι → E) (w : standardSimplex ℝ ι) :
    dualBarycenter x w = Finset.univ.centerMass w x :=
  (Finset.univ.centerMass_eq_of_sum_1 x (standardSimplex.sum_eq_one w)).symm

/-- The dual objective at arbitrary real weights is the weighted sum of the squared norms
minus the squared norm of their weighted barycenter. -/
@[expose] def dualObjective [Fintype ι] [AddCommMonoid E] [Norm E] [SMul ℝ E]
    (x : ι → E) (w : ι → ℝ) : ℝ :=
  (∑ i, w i * ‖x i‖ ^ 2) - ‖dualBarycenter x w‖ ^ 2

/-- The dual objective evaluates to the quadratic formula in the points and their weighted
barycenter for every real weight vector. -/
@[simp] theorem dualObjective_eq [Fintype ι] [AddCommMonoid E] [Norm E] [SMul ℝ E]
    (x : ι → E) (w : ι → ℝ) :
    dualObjective x w = (∑ i, w i * ‖x i‖ ^ 2) - ‖dualBarycenter x w‖ ^ 2 :=
  rfl

/-- The weighted average of squared distances to a feasible center is at most its squared
radius when the weights are nonnegative and sum to one. -/
theorem sum_weighted_norm_sub_sq_le_radiusSq [Fintype ι] [NormedAddCommGroup E]
    {x : ι → E} {z : PrimalPoint E} (hz : z ∈ feasibleSet x) (w : standardSimplex ℝ ι) :
    (∑ i, w i * ‖x i - z.center‖ ^ 2) ≤ z.radiusSq := by
  calc
    (∑ i, w i * ‖x i - z.center‖ ^ 2) ≤ ∑ i, w i * z.radiusSq :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((mem_feasibleSet x z).1 hz i) (w.2.1 i)
    _ = z.radiusSq := by rw [← Finset.sum_mul, standardSimplex.sum_eq_one w, one_mul]

/-- Every simplex multiplier has dual objective at most the squared radius of every feasible
enclosing ball in a real inner product space. -/
theorem dualObjective_le_radiusSq [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ι → E} {z : PrimalPoint E} (hz : z ∈ feasibleSet x) (w : standardSimplex ℝ ι) :
    dualObjective x w ≤ z.radiusSq := by
  calc
    dualObjective x w ≤ dualObjective x w + ‖dualBarycenter x w - z.center‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑ i, w i * ‖x i - z.center‖ ^ 2 :=
      (InnerProductSpace.sum_weighted_norm_sub_sq_eq Finset.univ x w
        (standardSimplex.sum_eq_one w) z.center).symm
    _ ≤ z.radiusSq := sum_weighted_norm_sub_sq_le_radiusSq hz w

end EnclosingBall
