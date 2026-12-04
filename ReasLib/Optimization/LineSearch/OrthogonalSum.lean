/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.OrthogonalSum
public import ReasLib.Optimization.LineSearch

/-!
# Weak Wolfe conditions under orthogonal extension

Extend a Euclidean objective to an orthogonal sum by projecting onto the
original coordinate summand. For a base point and displacement embedded in
that summand, the weak Wolfe conditions for the extended objective are
equivalent to those for the original objective. The proof transports objective
values, differentiability, and gradient pairings at both endpoints.
-/

public section

noncomputable section

universe u v

namespace LineSearch.IsWeakWolfe

/-- Weak Wolfe satisfaction for an embedded step is equivalent to weak Wolfe satisfaction
in the original coordinate summand. -/
theorem orthogonalSum_inl_iff {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ] {c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {x s : EuclideanSpace ℝ ι} :
    LineSearch.IsWeakWolfe c₁ c₂
        (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
        (EuclideanSpace.OrthogonalSum.inl (κ := κ) x)
        (EuclideanSpace.OrthogonalSum.inl (κ := κ) s) ↔
      LineSearch.IsWeakWolfe c₁ c₂ f x s := by
  have hsum :
      EuclideanSpace.OrthogonalSum.inl (κ := κ) x +
          EuclideanSpace.OrthogonalSum.inl (κ := κ) s =
        EuclideanSpace.OrthogonalSum.inl (κ := κ) (x + s) :=
    ((EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).map_add x s).symm
  constructor
  · intro h
    have hxDiff : DifferentiableAt ℝ f x :=
      EuclideanSpace.OrthogonalSum.Gradient.differentiableAt_objective_inl_iff.mp
        h.differentiableAt
    have hnextObjective :
        DifferentiableAt ℝ
          (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
          (EuclideanSpace.OrthogonalSum.inl (κ := κ) (x + s)) := by
      rw [← hsum]
      exact h.differentiableAtNext
    have hnextDiff : DifferentiableAt ℝ f (x + s) :=
      EuclideanSpace.OrthogonalSum.Gradient.differentiableAt_objective_inl_iff.mp
        hnextObjective
    refine {
      c₁_pos := h.c₁_pos
      c₁_lt_c₂ := h.c₁_lt_c₂
      c₂_lt_one := h.c₂_lt_one
      differentiableAt := hxDiff
      differentiableAtNext := hnextDiff
      armijo := ?_
      weakCurvature := ?_
    }
    · simpa only [hsum,
        EuclideanSpace.OrthogonalSum.Gradient.objective_inl,
        EuclideanSpace.OrthogonalSum.Gradient.gradient_objective_inl hxDiff,
        EuclideanSpace.OrthogonalSum.inner_inl] using h.armijo
    · simpa only [hsum,
        EuclideanSpace.OrthogonalSum.Gradient.gradient_objective_inl hxDiff,
        EuclideanSpace.OrthogonalSum.Gradient.gradient_objective_inl hnextDiff,
        EuclideanSpace.OrthogonalSum.inner_inl] using h.weakCurvature
  · intro h
    have hxObjective :
        DifferentiableAt ℝ
          (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
          (EuclideanSpace.OrthogonalSum.inl (κ := κ) x) :=
      EuclideanSpace.OrthogonalSum.Gradient.differentiableAt_objective_inl_iff.mpr
        h.differentiableAt
    have hnextObjectiveInl :
        DifferentiableAt ℝ
          (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
          (EuclideanSpace.OrthogonalSum.inl (κ := κ) (x + s)) :=
      EuclideanSpace.OrthogonalSum.Gradient.differentiableAt_objective_inl_iff.mpr
        h.differentiableAtNext
    have hnextObjective :
        DifferentiableAt ℝ
          (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
          (EuclideanSpace.OrthogonalSum.inl (κ := κ) x +
            EuclideanSpace.OrthogonalSum.inl (κ := κ) s) := by
      rw [hsum]
      exact hnextObjectiveInl
    refine {
      c₁_pos := h.c₁_pos
      c₁_lt_c₂ := h.c₁_lt_c₂
      c₂_lt_one := h.c₂_lt_one
      differentiableAt := hxObjective
      differentiableAtNext := hnextObjective
      armijo := ?_
      weakCurvature := ?_
    }
    · simpa only [hsum,
        EuclideanSpace.OrthogonalSum.Gradient.objective_inl,
        EuclideanSpace.OrthogonalSum.Gradient.gradient_objective_inl h.differentiableAt,
        EuclideanSpace.OrthogonalSum.inner_inl] using h.armijo
    · simpa only [hsum,
        EuclideanSpace.OrthogonalSum.Gradient.gradient_objective_inl h.differentiableAt,
        EuclideanSpace.OrthogonalSum.Gradient.gradient_objective_inl h.differentiableAtNext,
        EuclideanSpace.OrthogonalSum.inner_inl] using h.weakCurvature

end LineSearch.IsWeakWolfe
