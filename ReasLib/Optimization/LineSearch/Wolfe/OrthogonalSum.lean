/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.OrthogonalSum
public import ReasLib.Optimization.LineSearch.Wolfe.Map

public section

/-!
# Wolfe conditions on orthogonal-sum objectives
-/

noncomputable section

universe u v

namespace LineSearch.Wolfe

/-- The left-summand inclusion preserves and reflects weak Wolfe satisfaction for the
orthogonal-sum objective obtained by adding half the squared norm of the right coordinate. -/
theorem IsWeak.orthogonalSum_inl_iff {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ] {p : Coefficients}
    {f : EuclideanSpace ℝ ι → ℝ} {x s : EuclideanSpace ℝ ι} :
    IsWeak p (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
        (EuclideanSpace.OrthogonalSum.inl (κ := κ) x)
        (EuclideanSpace.OrthogonalSum.inl (κ := κ) s) ↔
      IsWeak p f x s := by
  apply IsWeak.map_iff (L := (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).toLinearMap)
  exact fun z ↦ EuclideanSpace.OrthogonalSum.Gradient.objective_inl f z

/-- The left-summand inclusion preserves and reflects strong Wolfe satisfaction for the
orthogonal-sum objective obtained by adding half the squared norm of the right coordinate. -/
theorem IsStrong.orthogonalSum_inl_iff {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ] {p : Coefficients}
    {f : EuclideanSpace ℝ ι → ℝ} {x s : EuclideanSpace ℝ ι} :
    IsStrong p (EuclideanSpace.OrthogonalSum.Gradient.objective (κ := κ) f)
        (EuclideanSpace.OrthogonalSum.inl (κ := κ) x)
        (EuclideanSpace.OrthogonalSum.inl (κ := κ) s) ↔
      IsStrong p f x s := by
  apply IsStrong.map_iff (L := (EuclideanSpace.OrthogonalSum.inl (ι := ι) (κ := κ)).toLinearMap)
  exact fun z ↦ EuclideanSpace.OrthogonalSum.Gradient.objective_inl f z

end LineSearch.Wolfe
