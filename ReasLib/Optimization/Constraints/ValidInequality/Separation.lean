/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import ReasLib.Analysis.Normed.CoordinateDual

/-!
# Linear inequalities separating a point from a convex set

A point outside a closed convex set in finite real coordinate space
strictly violates a dot-product inequality valid on the set. For the
convex hull of a finite sample, the same inequality bounds every sample
point and gives a positive separation margin at the excluded point.
-/

open scoped Matrix

public section

variable {i n : ℕ}

/-- A point outside a closed convex set in real coordinate space strictly violates a
dot-product inequality valid throughout the set. -/
theorem exists_valid_inequality_of_not_mem_closed_convex
    (S : Set (Fin n → ℝ)) (ybar : Fin n → ℝ)
    (hconv : Convex ℝ S) (hclosed : IsClosed S) (hnotmem : ybar ∉ S) :
    ∃ a : Fin n → ℝ, ∃ b : ℝ, is_valid_inequality S a b ∧ b < a ⬝ᵥ ybar := by
  obtain ⟨f, b, hsep, hybar⟩ := geometric_hahn_banach_closed_point hconv hclosed hnotmem
  obtain ⟨a, hrep⟩ := strongDual_eq_dotProduct_fin f
  refine ⟨a, b, is_valid_inequality_iff.mpr ?_, ?_⟩
  · intro x hx
    rw [← hrep x]
    exact (hsep x hx).le
  · rw [← hrep ybar]
    exact hybar

/-- A point outside the convex hull of a finite family of real vectors strictly violates
a dot-product inequality valid on the whole hull. -/
theorem exists_valid_inequality_of_not_mem_convexHull
    (y : Fin i → Fin n → ℝ)
    (ybar : Fin n → ℝ)
    (hnotmem : ybar ∉ convexHull ℝ (Set.range y)) :
    ∃ a : Fin n → ℝ, ∃ b : ℝ,
      is_valid_inequality (convexHull ℝ (Set.range y)) a b ∧
        b < a ⬝ᵥ ybar := by
  exact exists_valid_inequality_of_not_mem_closed_convex (convexHull ℝ (Set.range y)) ybar
    (convex_convexHull ℝ (Set.range y)) ((Set.finite_range y).isClosed_convexHull ℝ) hnotmem

/-- If a point lies outside the convex hull of a finite sample, there are coefficients `a`
and a threshold `b` such that `a ⬝ᵥ y h ≤ b` for every sample and `a ⬝ᵥ ybar - b`
is positive. -/
theorem exists_separating_sample_inequality
    (y : Fin i → Fin n → ℝ)
    (ybar : Fin n → ℝ)
    (hnotmem : ybar ∉ convexHull ℝ (Set.range y)) :
    ∃ a : Fin n → ℝ, ∃ b : ℝ,
      (∀ h : Fin i, a ⬝ᵥ y h ≤ b) ∧
        0 < a ⬝ᵥ ybar - b := by
  obtain ⟨a, b, hvalid, hybar⟩ := exists_valid_inequality_of_not_mem_convexHull y ybar hnotmem
  refine ⟨a, b, ?_, sub_pos.mpr hybar⟩
  intro h
  exact is_valid_inequality_iff.mp hvalid
    (subset_convexHull ℝ (Set.range y) (Set.mem_range_self h))
