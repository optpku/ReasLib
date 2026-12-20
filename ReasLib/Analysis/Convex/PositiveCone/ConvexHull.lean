/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.Closure
public import ReasLib.Analysis.Convex.PositiveCone

/-!
# Conical and convex hulls

For a convex set, the hull under strictly positive scaling is the carrier of its bundled
convex cone hull. Convex hulls preserve closure under strictly positive scaling, and
taking the conical hull commutes with taking the convex hull. The closed conical hull
of a convex hull is the closure of the corresponding bundled convex cone hull.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open scoped Pointwise

universe u

namespace Set

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The conical hull of a convex set is the carrier of its bundled convex cone hull. -/
lemma conicalHull_eq_convexConeHull_of_convex {C : Set E} (hC : Convex ℝ C) :
    conicalHull C = (ConvexCone.hull ℝ C : Set E) := by
  -- Both sides describe the strictly positive scalar multiples of `C`.
  ext x
  rw [conicalHull_eq_pos_smul]
  change x ∈ (Ioi (0 : ℝ) : Set ℝ) • C ↔ x ∈ ConvexCone.hull ℝ C
  rw [ConvexCone.mem_hull_of_convex hC]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    exact ⟨a, ha, Set.mem_smul_set.mpr ⟨y, hy, rfl⟩⟩
  · rintro ⟨a, ha, hx⟩
    rcases Set.mem_smul_set.mp hx with ⟨y, hy, rfl⟩
    exact Set.mem_smul.mpr ⟨a, ha, y, hy, rfl⟩

/-- The convex hull of a strictly positive cone is a strictly positive cone. -/
lemma IsPositiveCone.convexHull {K : Set E} (hK : IsPositiveCone K) :
    IsPositiveCone (_root_.convexHull ℝ K) := by
  rw [isPositiveCone_iff_eq_pos_smul]
  -- The unit scalar gives one inclusion, and convex hull commutes with fixed scaling.
  refine Subset.antisymm ?_ ?_
  · intro x hx
    exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · intro x hx
    rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, rfl⟩
    have hsubset : a • _root_.convexHull ℝ K ⊆ _root_.convexHull ℝ K := by
      calc
        a • _root_.convexHull ℝ K = _root_.convexHull ℝ (a • K) := (convexHull_smul a K).symm
        _ ⊆ _root_.convexHull ℝ K := convexHull_mono (hK.smul_subset ha)
    exact hsubset (Set.smul_mem_smul_set hy)

/-- Taking the conical hull after the convex hull agrees with taking the convex hull
after the conical hull. -/
theorem conicalHull_convexHull_eq_convexHull_conicalHull (C : Set E) :
    conicalHull (convexHull ℝ C) = convexHull ℝ (conicalHull C) := by
  refine Subset.antisymm ?_ ?_
  · -- The convex hull of a positive cone is a positive cone, so conical hull minimality applies.
    exact conicalHull_min (isCone_conicalHull C).convexHull
      (convexHull_mono (subset_conicalHull C))
  · -- The conical hull of the convex hull is convex, so convex hull minimality applies.
    refine convexHull_min ?_ ?_
    · exact conicalHull_min (isCone_conicalHull (convexHull ℝ C))
        ((subset_convexHull ℝ C).trans (subset_conicalHull (convexHull ℝ C)))
    · rw [conicalHull_eq_convexConeHull_of_convex (convex_convexHull ℝ C)]
      exact (ConvexCone.hull ℝ (convexHull ℝ C)).convex

/-- The conical hull of the convex hull of a set is the carrier of the smallest bundled
convex cone containing the set. -/
theorem conicalHull_convexHull_eq_convexConeHull (C : Set E) :
    conicalHull (convexHull ℝ C) = (ConvexCone.hull ℝ C : Set E) := by
  rw [conicalHull_eq_convexConeHull_of_convex (convex_convexHull ℝ C)]
  refine Subset.antisymm ?_ ?_
  · -- The convex hull of `C` is already contained in the convex cone hull of `C`.
    change ConvexCone.hull ℝ (convexHull ℝ C) ≤ ConvexCone.hull ℝ C
    exact ConvexCone.hull_min <|
      convexHull_min ConvexCone.subset_hull (ConvexCone.hull ℝ C).convex
  · -- Conversely, `C` lies in its convex hull.
    change ConvexCone.hull ℝ C ≤ ConvexCone.hull ℝ (convexHull ℝ C)
    exact ConvexCone.hull_min <|
      (subset_convexHull ℝ C).trans ConvexCone.subset_hull

end

section

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [ContinuousAdd E] [ContinuousConstSMul ℝ E]

/-- The closed conical hull of the convex hull of a set is the carrier of the closure of
its bundled convex cone hull, under continuity of addition and of fixed scalar multiplication. -/
theorem closedConicalHull_convexHull_eq_closure_convexConeHull (C : Set E) :
    closedConicalHull (convexHull ℝ C) = ((ConvexCone.hull ℝ C).closure : Set E) := by
  calc
    closedConicalHull (convexHull ℝ C) = closure (conicalHull (convexHull ℝ C)) :=
      (closure_conicalHull_eq_closedConicalHull (convexHull ℝ C)).symm
    _ = closure (ConvexCone.hull ℝ C : Set E) := by
      rw [conicalHull_convexHull_eq_convexConeHull]
    _ = ((ConvexCone.hull ℝ C).closure : Set E) := by
      rw [← ConvexCone.coe_closure]

end

end Set
