/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.Vector
public import ReasLib.Optimization.Constraints.IndexedFeasibleSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Mixed equality and inequality constraints

The first block of constraints must vanish and the remaining constraints
must be nonnegative. The signed residual keeps the equality values and
clips each inequality value above at zero. Feasibility is equivalent to a
zero residual, and the Euclidean norm of the residual is the distance of
the constraint-value vector to the set of admissible constraint values.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.1.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.Constraints

variable {n m : ℕ}

/-- The feasible constraint-value set for an equality/inequality split with the first
`eqCount` coordinates constrained to vanish and the remaining coordinates constrained to be
nonnegative. -/
def mixedConstraintSet (eqCount : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {c | (∀ i : Fin m, i.1 < eqCount → c i = 0) ∧
      ∀ i : Fin m, eqCount ≤ i.1 → 0 ≤ c i}

/-- Membership in `mixedConstraintSet eqCount` is exactly the equality and inequality
conditions on the constraint-value vector. -/
theorem mem_mixedConstraintSet_iff
    (eqCount : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    c ∈ mixedConstraintSet eqCount ↔
      (∀ i : Fin m, i.1 < eqCount → c i = 0) ∧
        ∀ i : Fin m, eqCount ≤ i.1 → 0 ≤ c i :=
  Iff.rfl

/-- The mixed constraint residual keeps the first `eqCount` coordinates and replaces each
remaining coordinate `c i` by `min (c i) 0`. -/
def mixedConstraintResidual (eqCount : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ if i.1 < eqCount then c i else min (c i) 0

/-- For nonnegative `y`, the absolute value of the signed violation `min a 0` is at most
the distance from `a` to `y`. -/
private lemma abs_min_zero_le_abs_sub_of_nonneg (a y : ℝ) (hy : 0 ≤ y) :
    |min a 0| ≤ |a - y| := by
  -- Split by the sign of `a`, so `min a 0` becomes either `a` or `0`.
  by_cases ha : a ≤ 0
  · rw [min_eq_left ha, abs_of_nonpos ha, abs_of_nonpos]
    · linarith
    · linarith
  · have ha' : 0 ≤ a := le_of_lt (lt_of_not_ge ha)
    rw [min_eq_right ha']
    simp

/-- The Euclidean norm of the mixed constraint residual is the distance from the vector
to the set with zero equality coordinates and nonnegative inequality coordinates. -/
theorem norm_mixedConstraintResidual_eq_infDist (eqCount : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    ‖mixedConstraintResidual eqCount c‖ = Metric.infDist c (mixedConstraintSet eqCount) := by
  let y0 : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ if i.1 < eqCount then 0 else max (c i) 0
  have hy0_mem : y0 ∈ mixedConstraintSet eqCount := by
    rw [mem_mixedConstraintSet_iff]
    constructor
    · intro i hi
      simp [y0, hi]
    · intro i hi
      simp [y0, not_lt_of_ge hi]
  have hy0_dist : dist c y0 = ‖mixedConstraintResidual eqCount c‖ := by
    have hsub : c - y0 = mixedConstraintResidual eqCount c := by
      ext i
      by_cases hi : i.1 < eqCount
      · simp [mixedConstraintResidual, y0, PiLp.toLp_apply, hi]
      · by_cases hci : c i ≤ 0
        · simp [mixedConstraintResidual, y0, PiLp.toLp_apply, hi,
            max_eq_right hci, min_eq_left hci]
        · have hci' : 0 ≤ c i := le_of_lt (lt_of_not_ge hci)
          simp [mixedConstraintResidual, y0, PiLp.toLp_apply, hi,
            max_eq_left hci', min_eq_right hci']
    rw [dist_eq_norm, hsub]
  refine le_antisymm ?_ ?_
  · -- Compare squared coordinates against an arbitrary feasible constraint vector.
    refine (Metric.le_infDist ⟨y0, hy0_mem⟩).2 ?_
    intro y hy
    obtain ⟨hEq, hIneq⟩ := (mem_mixedConstraintSet_iff eqCount y).1 hy
    have hsq : ‖mixedConstraintResidual eqCount c‖ ^ (2 : ℕ) ≤ dist c y ^ (2 : ℕ) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.dist_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 < eqCount
      · simp [mixedConstraintResidual, PiLp.toLp_apply, hi, hEq i hi, Real.norm_eq_abs]
      · have hcoord : ‖mixedConstraintResidual eqCount c i‖ ≤ dist (c i) (y i) := by
          simpa [mixedConstraintResidual, PiLp.toLp_apply, hi, Real.dist_eq, Real.norm_eq_abs]
            using abs_min_zero_le_abs_sub_of_nonneg (c i) (y i) (hIneq i (Nat.le_of_not_lt hi))
        exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
    have hnorm_nonneg : 0 ≤ ‖mixedConstraintResidual eqCount c‖ := norm_nonneg _
    have hdist_nonneg : 0 ≤ dist c y := dist_nonneg
    nlinarith
  · -- The clipped feasible vector realizes the reverse inequality.
    rw [← hy0_dist]
    exact Metric.infDist_le_dist_of_mem hy0_mem

/-- A constrained optimization problem with contiguous equality and inequality blocks: the first
`eqCount` constraints are equalities `cᵢ(x) = 0`, and the remaining constraints are inequalities
`cᵢ(x) ≥ 0`. -/
structure MixedConstraintProblem (n m : ℕ) where
  eqCount : ℕ
  eqCount_le : eqCount ≤ m
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ

namespace MixedConstraintProblem

/-- The feasible set consists of the points satisfying each equality constraint exactly and each
inequality constraint weakly. -/
def feasibleSet (problem : MixedConstraintProblem n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin m, i.1 < problem.eqCount → problem.constraint i x = 0) ∧
      ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ problem.constraint i x}

/-- A problem with contiguous constraint blocks has the indexed feasible set for the
initial equality block and the final inequality block. -/
theorem feasibleSet_eq_indexedFeasibleSet (problem : MixedConstraintProblem n m) :
    problem.feasibleSet =
      indexedFeasibleSet {i | i.1 < problem.eqCount} {i | problem.eqCount ≤ i.1}
        problem.constraint :=
  rfl

/-- The feasible constraint-value set `C` consists of the vectors whose equality coordinates are
`0` and whose inequality coordinates are nonnegative. -/
def feasibleConstraintSet (problem : MixedConstraintProblem n m) : Set (EuclideanSpace ℝ (Fin m)) :=
  mixedConstraintSet problem.eqCount

/-- The constraint-value map `x ↦ c(x)` records the values of all constraints at `x`. -/
def constraintMap (problem : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  dual_constraint_vector problem.constraint x

/-- Evaluating `problem.constraintMap x` assembles all constraint values into the vector `c(x)`. -/
theorem constraintMap_eq (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    problem.constraintMap x = WithLp.toLp 2 (fun i ↦ problem.constraint i x) :=
  rfl

/-- The signed violation vector `c⁻(x)` keeps equality constraints unchanged and replaces each
inequality constraint value by `min (cᵢ(x)) 0`. -/
def constraintViolation (problem : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    if i.1 < problem.eqCount then problem.constraint i x else min (problem.constraint i x) 0

/-- Evaluating `problem.constraintViolation x` keeps equality coordinates and takes
the minimum with zero on inequality coordinates. -/
theorem constraintViolation_eq (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    problem.constraintViolation x =
      WithLp.toLp 2
        (fun i ↦
          if i.1 < problem.eqCount then
            problem.constraint i x
          else
            min (problem.constraint i x) 0) :=
  rfl

/-- Membership in `problem.feasibleSet` is exactly the conjunction of the equality and inequality
constraints. -/
theorem mem_feasibleSet_iff (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.feasibleSet ↔
      (∀ i : Fin m, i.1 < problem.eqCount → problem.constraint i x = 0) ∧
        ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ problem.constraint i x :=
  Iff.rfl

/-- Membership in `problem.feasibleConstraintSet` is exactly the sign condition defining
the feasible constraint-value region `C`. -/
theorem mem_feasibleConstraintSet_iff
    (problem : MixedConstraintProblem n m) (c : EuclideanSpace ℝ (Fin m)) :
    c ∈ problem.feasibleConstraintSet ↔
      (∀ i : Fin m, i.1 < problem.eqCount → c i = 0) ∧
        ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ c i :=
  mem_mixedConstraintSet_iff problem.eqCount c

/-- A point is feasible exactly when its constraint-value vector belongs to the feasible
constraint-value set `C`. -/
theorem mem_iff_constraintMap_mem_feasibleConstraintSet
    (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.feasibleSet ↔ problem.constraintMap x ∈ problem.feasibleConstraintSet := by
  constructor
  · intro hx
    -- Feasibility on points and on constraint vectors are the same coordinatewise conditions.
    rw [problem.mem_feasibleConstraintSet_iff]
    simpa [MixedConstraintProblem.constraintMap]
      using (problem.mem_feasibleSet_iff x).1 hx
  · intro hx
    -- The feasible constraint-value conditions transfer back to the original point.
    exact (problem.mem_feasibleSet_iff x).2 <| by
      rw [problem.mem_feasibleConstraintSet_iff] at hx
      simpa [MixedConstraintProblem.constraintMap] using hx

/-- A point is feasible exactly when its constraint-violation vector vanishes. -/
theorem mem_iff_constraintViolation_eq_zero
    (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.feasibleSet ↔ problem.constraintViolation x = 0 := by
  constructor
  · intro hx
    -- Every coordinate of the violation vector vanishes at a feasible point.
    ext i
    rcases (problem.mem_feasibleSet_iff x).1 hx with ⟨hEq, hIneq⟩
    by_cases hi : i.1 < problem.eqCount
    · simpa [MixedConstraintProblem.constraintViolation, PiLp.toLp_apply, hi]
        using hEq i hi
    · have hige : problem.eqCount ≤ i.1 := Nat.le_of_not_lt hi
      have hnonneg : 0 ≤ problem.constraint i x := hIneq i hige
      simp [MixedConstraintProblem.constraintViolation, PiLp.toLp_apply, hi, min_eq_right hnonneg]
  · intro hzero
    -- Reading the zero vector coordinatewise recovers the equality and inequality conditions.
    exact (problem.mem_feasibleSet_iff x).2 <| by
      constructor
      · intro i hi
        have hcoord := congrArg (fun c : EuclideanSpace ℝ (Fin m) ↦ c i) hzero
        simpa [MixedConstraintProblem.constraintViolation, PiLp.toLp_apply, hi] using hcoord
      · intro i hi
        have hcoord := congrArg (fun c : EuclideanSpace ℝ (Fin m) ↦ c i) hzero
        by_cases hci : problem.constraint i x ≤ 0
        · have hzeroCoord : problem.constraint i x = 0 := by
            simpa [MixedConstraintProblem.constraintViolation, PiLp.toLp_apply, not_lt_of_ge hi,
              min_eq_left hci] using hcoord
          linarith
        · linarith

/-- The Euclidean norm of the violation vector equals the distance from `problem.constraintMap x`
to the feasible constraint-value set. -/
theorem norm_constraintViolation_eq_infDist
    (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    ‖problem.constraintViolation x‖ =
      Metric.infDist (problem.constraintMap x) problem.feasibleConstraintSet :=
  norm_mixedConstraintResidual_eq_infDist problem.eqCount (problem.constraintMap x)

end MixedConstraintProblem

end ReasLib.Optimization.Constraints
