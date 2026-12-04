/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import ReasLib.Optimization.EqualityConstrained.LinearProblem
import ReasLib.LinearAlgebra.Matrix.Euclidean.Adjoint

/-!
# Coordinate KKT conditions for affine equalities

An affine equality-constrained problem with constraint matrix `A` and
target `b` is presented as an indexed family of residuals given by the
coordinates of `Aᵀx - b`. The presentation preserves the objective and
feasible set. At a point where the objective is differentiable, the
Euclidean KKT condition for multiplier `λ` is equivalent to feasibility
and the matrix stationarity equation `∇f(x) = Aλ`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

open Matrix

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)

namespace LinearEqualityConstrainedProblem

/-- The indexed coordinate presentation of the affine equality constraints. -/
def toIndexedProblem (problem : LinearEqualityConstrainedProblem n m) :
    ReasLib.IndexedConstraintProblem (Fin m) (Fin n → ℝ) Set.univ (∅ : Set (Fin m)) where
  objective := fun x ↦ problem.objective (WithLp.toLp 2 x)
  constraint := fun i x ↦
    (problem.constraintMatrixᵀ *ᵥ x - problem.constraintTarget.ofLp) i
  cover := by
    ext i
    simp
  disjoint := by
    simp

/-- The transported objective evaluates at the original Euclidean point. -/
@[simp] theorem toIndexedProblem_objective_apply
    (problem : LinearEqualityConstrainedProblem n m) (x : Point) :
    problem.toIndexedProblem.objective x.ofLp = problem.objective x := by
  simp [toIndexedProblem]

/-- An indexed constraint evaluates to its affine residual. -/
@[simp] theorem toIndexedProblem_constraint_apply
    (problem : LinearEqualityConstrainedProblem n m) (i : Fin m) (x : Point) :
    problem.toIndexedProblem.constraint i x.ofLp =
      (problem.constraintMatrixᵀ *ᵥ x.ofLp - problem.constraintTarget.ofLp) i := by
  simp [toIndexedProblem]

/-- A Euclidean-space point is feasible for `problem.toIndexedProblem` exactly
when it is feasible for the original equality-constrained problem. -/
@[simp] theorem mem_toIndexedProblem_iff
    (problem : LinearEqualityConstrainedProblem n m) (x : Point) :
    x.ofLp ∈ problem.toIndexedProblem.toMinimizationProblem.feasibleSet ↔ x ∈ problem.feasibleSet := by
  constructor
  · intro hx
    have h_constraints :
        ∀ i : Fin m,
          problem.toIndexedProblem.constraint i x.ofLp = 0 := by
      intro i
      exact (problem.toIndexedProblem.mem_feasibleSet_iff x.ofLp).1 hx |>.1 i (by simp)
    refine (problem.mem_feasibleSet_iff x).2 ?_
    ext i
    exact sub_eq_zero.mp <| by
      simpa using h_constraints i
  · intro hx
    have h_eq :
        problem.constraintMatrixᵀ *ᵥ x.ofLp = problem.constraintTarget.ofLp :=
      (problem.mem_feasibleSet_iff x).1 hx
    refine (problem.toIndexedProblem.mem_feasibleSet_iff x.ofLp).2 ?_
    refine ⟨?_, ?_⟩
    · intro i hi
      have hcoord :
          (problem.constraintMatrixᵀ *ᵥ x.ofLp) i = problem.constraintTarget.ofLp i := by
        exact congrArg (fun v : Fin m → ℝ ↦ v i) h_eq
      exact sub_eq_zero.mpr <| by
        simpa using hcoord
    · intro i hi
      simp at hi

/-- For a specified multiplier, the Euclidean KKT conditions are feasibility and
the gradient equation with the constraint matrix. -/
theorem isEuclideanKKTPoint_iff
    (problem : LinearEqualityConstrainedProblem n m) (x : Point)
    (multiplier : Multiplier)
    (hDiff : DifferentiableAt ℝ problem.objective x) :
    problem.toIndexedProblem.IsEuclideanKKTPoint x multiplier.ofLp ↔
      x ∈ problem.feasibleSet ∧ gradient problem.objective x = problem.constraintMatrix.mulVec multiplier :=
  by
  have hlag_eq :
      problem.toIndexedProblem.euclideanLagrangian multiplier.ofLp =
        fun y : Point ↦
          problem.objective y -
            inner ℝ y (Matrix.toEuclideanLin problem.constraintMatrix multiplier) +
              inner ℝ problem.constraintTarget multiplier := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    have hcoord' : (EuclideanSpace.equiv (Fin n) ℝ) y = y.ofLp := rfl
    -- Rewrite the indexed Lagrangian into the source objective minus the affine constraint
    -- pairing `⟪y, A λ⟫`, plus the constant correction `⟪b, λ⟫`.
    calc
      problem.toIndexedProblem.euclideanLagrangian multiplier.ofLp y
          = problem.objective (WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y)) -
              ∑ i : Fin m,
                multiplier i *
                  ((problem.constraintMatrix.transpose.mulVec y - problem.constraintTarget) i) := by
                    simp [ReasLib.IndexedConstraintProblem.euclideanLagrangian,
                      ReasLib.IndexedConstraintProblem.lagrangian,
                      LinearEqualityConstrainedProblem.toIndexedProblem,
                      hcoord']
      _ = problem.objective y -
            inner ℝ y (Matrix.toEuclideanLin problem.constraintMatrix multiplier) +
              inner ℝ problem.constraintTarget multiplier := by
            rw [hcoord, transpose_constraint_sum_eq_inner]
            ring
  have hlinfun :
      (((InnerProductSpace.toDual ℝ Point)
          (Matrix.toEuclideanLin problem.constraintMatrix multiplier)) : Point → ℝ) =
        fun z : Point ↦ inner ℝ z (Matrix.toEuclideanLin problem.constraintMatrix multiplier) := by
    funext z
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hlin :
      HasGradientAt
        (fun z : Point ↦ inner ℝ z (Matrix.toEuclideanLin problem.constraintMatrix multiplier))
        (Matrix.toEuclideanLin problem.constraintMatrix multiplier) x := by
    rw [← hlinfun]
    have h :=
      (((InnerProductSpace.toDual ℝ Point)
          (Matrix.toEuclideanLin problem.constraintMatrix multiplier)).hasFDerivAt.hasGradientAt :
        HasGradientAt
          (((InnerProductSpace.toDual ℝ Point)
            (Matrix.toEuclideanLin problem.constraintMatrix multiplier)) : Point → ℝ)
          ((InnerProductSpace.toDual ℝ Point).symm
            ((InnerProductSpace.toDual ℝ Point)
              (Matrix.toEuclideanLin problem.constraintMatrix multiplier))) x)
    simpa using h
  have hgrad_eq :
      gradient
          (problem.toIndexedProblem.euclideanLagrangian multiplier.ofLp)
          x =
        gradient problem.objective x -
          Matrix.toEuclideanLin problem.constraintMatrix multiplier := by
    have hlag :
        HasGradientAt
          (fun y : Point ↦
            problem.objective y -
              inner ℝ y (Matrix.toEuclideanLin problem.constraintMatrix multiplier) +
                inner ℝ problem.constraintTarget multiplier)
          (gradient problem.objective x -
            Matrix.toEuclideanLin problem.constraintMatrix multiplier)
          x := by
      -- Differentiate the objective-minus-linear-functional presentation of the Lagrangian.
      simpa [gradient] using
        ((hDiff.hasGradientAt.hasFDerivAt.sub hlin.hasFDerivAt).add_const
          (inner ℝ problem.constraintTarget multiplier)).hasGradientAt
    simpa [hlag_eq] using hlag.gradient
  constructor
  · intro hKKT
    refine ⟨(problem.mem_toIndexedProblem_iff x).1 hKKT.1, ?_⟩
    -- On the equality-only bridge, stationarity is exactly `∇ f(x) = A λ`.
    have hstationary :
        gradient problem.objective x -
            Matrix.toEuclideanLin problem.constraintMatrix multiplier = 0 := by
      simpa [hgrad_eq] using ((problem.toIndexedProblem.isEuclideanKKTPoint_iff x multiplier.ofLp).1 hKKT).2.2.1
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (sub_eq_zero.mp hstationary)
  · rintro ⟨hx, hgradient⟩
    refine ⟨(problem.mem_toIndexedProblem_iff x).2 hx, ?_, ?_, ?_⟩
    · intro i hi
      cases hi
    · -- Replace indexed stationarity by the source matrix equality.
      have hgradient' :
          gradient problem.objective x =
            Matrix.toEuclideanLin problem.constraintMatrix multiplier := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg (WithLp.toLp 2) hgradient
      change gradient (problem.toIndexedProblem.euclideanLagrangian multiplier.ofLp) x = 0
      simpa [hgrad_eq] using sub_eq_zero.mpr hgradient'
    · intro i hi
      cases hi

end LinearEqualityConstrainedProblem
