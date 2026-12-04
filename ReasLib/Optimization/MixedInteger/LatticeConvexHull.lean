module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Combination
public import ReasLib.Optimization.MixedInteger

import Mathlib.Analysis.Convex.Segment

public section

open scoped IntegerVectorNotation

namespace IntegerLattice

variable {n : ℕ}

/-- Every `x : Fin n → ℝ` lies in the convex hull of the product of the floor/ceiling
pairs of its coordinates. -/
lemma mem_convexHull_floorCeilBox
    (x : Fin n → ℝ) :
    x ∈ convexHull ℝ
      (Set.univ.pi
        (fun i : Fin n ↦ ({(((Int.floor (x i)) : ℤ) : ℝ), (((Int.ceil (x i)) : ℤ) : ℝ)} : Set ℝ))) := by
  -- Place each coordinate in the convex hull of its floor/ceiling pair, then assemble them.
  refine mem_convexHull_pi ?_
  intro i hi
  have hfloorCeil : ((((Int.floor (x i)) : ℤ) : ℝ)) ≤ (((Int.ceil (x i)) : ℤ) : ℝ) := by
    exact_mod_cast Int.floor_le_ceil (x i)
  rw [convexHull_pair, segment_eq_Icc hfloorCeil]
  constructor
  · exact Int.floor_le (x i)
  · exact Int.le_ceil (x i)

/-- Every point in the product of the floor/ceiling pairs has integral coordinates. -/
lemma floorCeilBox_subset_integerVectors
    (x : Fin n → ℝ) :
    Set.univ.pi
        (fun i : Fin n ↦ ({(((Int.floor (x i)) : ℤ) : ℝ), (((Int.ceil (x i)) : ℤ) : ℝ)} : Set ℝ)) ⊆
      (ℤ^n : Set (Fin n → ℝ)) := by
  intro z hz
  rw [mem_integerVectors_iff_forall]
  intro i
  have hzi :
      z i ∈ ({(((Int.floor (x i)) : ℤ) : ℝ), (((Int.ceil (x i)) : ℤ) : ℝ)} : Set ℝ) := by
    exact hz i (by simp)
  rcases hzi with hzi | hzi
  · exact ⟨Int.floor (x i), hzi.symm⟩
  · exact ⟨Int.ceil (x i), hzi.symm⟩

end IntegerLattice
