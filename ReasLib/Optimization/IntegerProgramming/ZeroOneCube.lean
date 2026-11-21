module

public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
namespace ReasLib.Optimization.IntegerProgramming

/-- The `0,1` cube in `ℝ^n`, represented as the product set with each coordinate in `{0, 1}`. -/
def zero_one_cube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ ({0, 1} : Set ℝ)

/-- Membership in the `0,1` cube is equivalent to the coordinatewise `0/1` condition. -/
theorem mem_zero_one_cube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ zero_one_cube n ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [zero_one_cube]

/-- The `0,1` cube is contained in the product of unit intervals. -/
lemma zero_one_cube_subset_unit_box (n : ℕ) :
    zero_one_cube n ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rw [mem_zero_one_cube_iff] at hx
  rw [Set.mem_univ_pi]
  intro i
  rcases hx i with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

/-- The extreme points of the product of unit intervals are exactly the `0,1` cube. -/
lemma extremePoints_unit_box_eq_zero_one_cube (n : ℕ) :
    (Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ = zero_one_cube n := by
  rw [extremePoints_pi]
  ext x
  simp [zero_one_cube, Set.extremePoints_Icc, zero_le_one]

/-- The convex hull of a subset of the `0,1` cube is contained in the product of unit intervals. -/
lemma convexHull_subset_unit_box {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S ⊆ zero_one_cube n) :
    convexHull ℝ S ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  refine convexHull_min (hS.trans (zero_one_cube_subset_unit_box n)) ?_
  exact convex_pi (fun _ _ => convex_Icc (0 : ℝ) 1)

/-- Every point of a subset of the `0,1` cube is an extreme point of its convex hull. -/
lemma mem_extremePoints_convexHull_of_mem_zero_one_set
    {n : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hS : S ⊆ zero_one_cube n) (hx : x ∈ S) :
    x ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hxHull : x ∈ convexHull ℝ S := subset_convexHull ℝ S hx
  have hxBoxExtreme :
      x ∈ (Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ := by
    rw [extremePoints_unit_box_eq_zero_one_cube]
    exact hS hx
  apply inter_extremePoints_subset_extremePoints_of_subset (convexHull_subset_unit_box hS)
  exact ⟨hxHull, hxBoxExtreme⟩

/-- A subset of the `0,1` cube is exactly the set of extreme points of its convex hull. -/
theorem zero_one_set_eq_extremePoints_convexHull
    {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S ⊆ zero_one_cube n) :
    S = (convexHull ℝ S).extremePoints ℝ := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact mem_extremePoints_convexHull_of_mem_zero_one_set hS hx
  · exact extremePoints_convexHull_subset

end ReasLib.Optimization.IntegerProgramming
