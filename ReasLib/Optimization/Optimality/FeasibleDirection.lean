/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Feasible directions and tangent cones

A feasible direction is a nonzero vector whose ray stays in the feasible set
for all step sizes in some closed interval starting at zero. For a convex set,
the displacement from one feasible point to a distinct feasible point is a
feasible direction. With continuous scalar multiplication, feasible directions
belong to both the real tangent cone and the positive tangent cone.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.2.1.
-/

public section

open Filter
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vector `d` is a feasible direction of `X` at `xStar` when
`d ≠ 0` and there exists `δ > 0` such that `xStar + t • d ∈ X` for every `t ∈ Set.Icc (0 : ℝ) δ`.
Taking `t = 0` gives `xStar ∈ X`. -/
class IsFeasibleDirectionAt (X : Set E) (xStar d : E) : Prop where
  ne : d ≠ 0
  small_segment_mem : ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, xStar + t • d ∈ X

/-- A direction is feasible exactly when it is nonzero and its affine ray stays in `X`
on a closed interval from zero to a positive radius. -/
theorem isFeasibleDirectionAt_iff
    (X : Set E) (xStar d : E) :
    IsFeasibleDirectionAt X xStar d ↔
      d ≠ 0 ∧
        ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, xStar + t • d ∈ X := by
  constructor
  · intro h
    exact ⟨h.ne, h.small_segment_mem⟩
  · rintro ⟨hne, hsmall_segment_mem⟩
    exact ⟨hne, hsmall_segment_mem⟩

/-- A feasible direction is based at a feasible point. -/
theorem IsFeasibleDirectionAt.mem
    {X : Set E} {xStar d : E}
    (h : IsFeasibleDirectionAt X xStar d) :
    xStar ∈ X := by
  rcases h.small_segment_mem with ⟨δ, hδ, hsmall_segment_mem⟩
  simpa using hsmall_segment_mem 0 ⟨le_rfl, hδ.le⟩

/-- A feasible direction stays in `X` for all sufficiently small nonnegative parameters. -/
theorem IsFeasibleDirectionAt.eventually_mem_nhdsWithin
    {X : Set E} {xStar d : E}
    (h : IsFeasibleDirectionAt X xStar d) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0), xStar + t • d ∈ X := by
  rcases h.small_segment_mem with ⟨δ, hδ, hsmall_segment_mem⟩
  -- The witness interval `[0, δ]` is a right-neighborhood of `0` inside `Set.Ici 0`.
  filter_upwards [Icc_mem_nhdsGE hδ] with t ht
  -- Every point of that interval satisfies the feasible-ray condition.
  exact hsmall_segment_mem t ht

/-- The set of all feasible directions of `X` at `xStar`. -/
@[expose] def feasibleDirections (xStar : E) (X : Set E) : Set E :=
  { d | IsFeasibleDirectionAt X xStar d }

/-- Membership in `feasibleDirections xStar X` is exactly the feasible-direction predicate. -/
theorem mem_feasibleDirections_iff
    (xStar d : E) (X : Set E) :
    d ∈ feasibleDirections xStar X ↔ IsFeasibleDirectionAt X xStar d :=
  Iff.rfl

variable [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- Every feasible direction of `X` at `xStar` belongs to the real tangent cone of `X` there. -/
theorem IsFeasibleDirectionAt.mem_tangentConeAt
    {X : Set E} {xStar d : E}
    (h : IsFeasibleDirectionAt X xStar d) :
    d ∈ tangentConeAt ℝ X xStar := by
  -- Use the feasible ray with positive parameters to match the tangent-cone API.
  refine mem_tangentConeAt_of_add_smul_mem (Filter.tendsto_id'.2 <| nhdsGT_le_nhdsNE 0) ?_
  -- Restrict the nonnegative-neighborhood statement to the punctured right neighborhood.
  exact h.eventually_mem_nhdsWithin.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- The feasible directions of `X` at `xStar` form a subset of the real tangent cone of `X` there. -/
theorem feasibleDirections_subset_tangentConeAt
    (xStar : E) (X : Set E) :
    feasibleDirections xStar X ⊆ tangentConeAt ℝ X xStar := by
  intro d hd
  exact (mem_feasibleDirections_iff xStar d X).mp hd |>.mem_tangentConeAt
