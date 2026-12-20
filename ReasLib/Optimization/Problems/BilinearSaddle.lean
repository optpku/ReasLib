/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.StructuredObjective
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bilinear saddle-point problems

A primal point `x` and dual point `w` range over closed convex sets, with
payoff `⟪A x, w⟫ + ⟪c, x⟫ + ⟪b, w⟫`. The coupling can be viewed as a linear map
from the primal space into the strong dual of the dual space. For bounded
feasible sets and a finite-dimensional primal space, the same payoff is
realized by a structured objective model.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 7.
-/

@[expose] public section

noncomputable section

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A bilinear saddle-point problem consists of closed convex feasible sets `Q_p ⊆ E` and
`Q_d ⊆ F`, a linear operator `A : E → F`, and linear terms given by vectors `c ∈ E` and
`b ∈ F`. Its saddle function is
`(x, w) ↦ ⟪A x, w⟫ + ⟪c, x⟫ + ⟪b, w⟫` on `Q_p × Q_d`. -/
structure BilinearSaddlePointProblem (E : Type u) (F : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  /-- The primal feasible set `Q_p ⊆ E`. -/
  primalSet : Set E
  /-- The primal feasible set is closed. -/
  primalSet_closed : IsClosed primalSet
  /-- The primal feasible set is convex. -/
  primalSet_convex : Convex ℝ primalSet
  /-- The dual feasible set `Q_d ⊆ F`. -/
  dualSet : Set F
  /-- The dual feasible set is closed. -/
  dualSet_closed : IsClosed dualSet
  /-- The dual feasible set is convex. -/
  dualSet_convex : Convex ℝ dualSet
  /-- The linear operator `A : E → F` defining the bilinear coupling term. -/
  linearMap : E →ₗ[ℝ] F
  /-- The primal linear term `c ∈ E`. -/
  primalLinearTerm : E
  /-- The dual linear term `b ∈ F`. -/
  dualLinearTerm : F

namespace BilinearSaddlePointProblem

/-- The canonical dual-valued coupling `x ↦ ⟪A x, ·⟫` attached to a bilinear saddle-point
problem. -/
abbrev couplingMap (problem : BilinearSaddlePointProblem E F) : E →ₗ[ℝ] StrongDual ℝ F :=
  (InnerProductSpace.toDualMap ℝ F).toLinearMap.comp problem.linearMap

/-- Evaluating `couplingMap` recovers the bilinear term `⟪A x, w⟫`. -/
@[simp] theorem couplingMap_apply
    (problem : BilinearSaddlePointProblem E F) (x : E) (w : F) :
    problem.couplingMap x w = inner ℝ (problem.linearMap x) w := by
  simp [couplingMap, InnerProductSpace.toDualMap_apply_apply]

/-- The canonical saddle function
`(x, w) ↦ ⟪A x, w⟫ + ⟪c, x⟫ + ⟪b, w⟫` on `Q_p × Q_d`. -/
def saddleFunction (problem : BilinearSaddlePointProblem E F) :
    problem.primalSet → problem.dualSet → ℝ :=
  fun x w ↦
    problem.couplingMap (x : E) w +
      inner ℝ problem.primalLinearTerm (x : E) +
      inner ℝ problem.dualLinearTerm (w : F)

-- Proof sketch: unfold `saddleFunction`; the displayed equality is exactly the defining bilinear
-- affine expression on `Q_p × Q_d`.
/-- Evaluating the saddle function recovers the bilinear term `⟪A x, w⟫` together with the linear
contributions `⟪c, x⟫` and `⟪b, w⟫`. -/
@[simp] theorem saddleFunction_apply (problem : BilinearSaddlePointProblem E F)
    (x : problem.primalSet) (w : problem.dualSet) :
    problem.saddleFunction x w =
      inner ℝ (problem.linearMap (x : E)) (w : F) +
        inner ℝ problem.primalLinearTerm (x : E) +
        inner ℝ problem.dualLinearTerm (w : F) := by
  simp [saddleFunction]

section StructuredObjectiveBridge

/-- The primal linear functional is continuous on the primal feasible set. -/
private lemma smoothPartContinuousOn (problem : BilinearSaddlePointProblem E F) :
    ContinuousOn (InnerProductSpace.toDualMap ℝ E problem.primalLinearTerm) problem.primalSet := by
  -- The smooth part is a continuous linear functional, so its restriction is continuous on any set.
  simpa using
    (InnerProductSpace.toDualMap ℝ E problem.primalLinearTerm).continuous.continuousOn

/-- The primal linear functional is convex on the primal feasible set. -/
private lemma smoothPartConvexOn (problem : BilinearSaddlePointProblem E F) :
    ConvexOn ℝ problem.primalSet (InnerProductSpace.toDualMap ℝ E problem.primalLinearTerm) := by
  -- A linear functional is convex on every convex set, so we reuse the stored convexity of `Q_p`.
  simpa using
    (InnerProductSpace.toDualMap ℝ E problem.primalLinearTerm).toLinearMap.convexOn
      problem.primalSet_convex

/-- The negated dual linear functional is continuous on the dual feasible set. -/
private lemma dualPenaltyContinuousOn (problem : BilinearSaddlePointProblem E F) :
    ContinuousOn (-InnerProductSpace.toDualMap ℝ F problem.dualLinearTerm) problem.dualSet := by
  -- Negating a continuous linear functional preserves continuity on the feasible set.
  exact (-InnerProductSpace.toDualMap ℝ F problem.dualLinearTerm).continuous.continuousOn

/-- The negated dual linear functional is convex on the dual feasible set. -/
private lemma dualPenaltyConvexOn (problem : BilinearSaddlePointProblem E F) :
    ConvexOn ℝ problem.dualSet (-InnerProductSpace.toDualMap ℝ F problem.dualLinearTerm) := by
  refine ⟨problem.dualSet_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  -- Expanding the inner product on the second argument shows the convexity inequality is equality.
  simp [InnerProductSpace.toDualMap_apply_apply, inner_add_right, inner_smul_right, smul_eq_mul]

variable [FiniteDimensional ℝ E]

/-- A bilinear saddle-point problem with bounded feasible sets and a finite-dimensional primal
space defines a structured objective model with smooth part `⟪c, ·⟫` and penalty `−⟪b, ·⟫`. -/
def toStructuredObjectiveModel
    (problem : BilinearSaddlePointProblem E F)
    (hprimal_bounded : Bornology.IsBounded problem.primalSet)
    (hdual_bounded : Bornology.IsBounded problem.dualSet) :
    StructuredObjectiveModel E F where
  primalSet := problem.primalSet
  primalSet_bounded := hprimal_bounded
  primalSet_closed := problem.primalSet_closed
  primalSet_convex := problem.primalSet_convex
  dualSet := problem.dualSet
  dualSet_bounded := hdual_bounded
  dualSet_closed := problem.dualSet_closed
  dualSet_convex := problem.dualSet_convex
  smoothPart := InnerProductSpace.toDualMap ℝ E problem.primalLinearTerm
  dualPenalty := -InnerProductSpace.toDualMap ℝ F problem.dualLinearTerm
  linearMap := problem.couplingMap.toContinuousLinearMap
  -- The linear smooth part inherits continuity and convexity from its linear-functional structure.
  smoothPart_continuous := by exact smoothPartContinuousOn problem
  smoothPart_convex := by exact smoothPartConvexOn problem
  -- The dual penalty is the negative of a linear functional, so the same properties persist.
  dualPenalty_continuous := by exact dualPenaltyContinuousOn problem
  dualPenalty_convex := by exact dualPenaltyConvexOn problem

/-- The structured objective model of a bilinear saddle-point problem has the same saddle payoff
at each feasible pair. -/
@[simp] theorem toStructuredObjectiveModel_saddleFunction_apply
    (problem : BilinearSaddlePointProblem E F)
    (hprimal_bounded : Bornology.IsBounded problem.primalSet)
    (hdual_bounded : Bornology.IsBounded problem.dualSet)
    (x : problem.primalSet) (w : problem.dualSet) :
    (problem.toStructuredObjectiveModel hprimal_bounded hdual_bounded).saddleFunction x w =
    problem.saddleFunction x w := by
  simp [toStructuredObjectiveModel, saddleFunction, StructuredObjectiveModel.saddleFunction,
    sub_eq_add_neg, add_left_comm, add_comm]

end StructuredObjectiveBridge

end BilinearSaddlePointProblem
