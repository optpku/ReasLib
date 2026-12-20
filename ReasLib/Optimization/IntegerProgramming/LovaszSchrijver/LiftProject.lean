/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver
public import ReasLib.Optimization.IntegerProgramming.LiftProject
import ReasLib.Analysis.Convex.SupportingHyperplane
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász–Schrijver and coordinate lift-and-project hulls

When a coordinate takes values in the unit interval on a set, the linear
Lovász–Schrijver relaxation is contained in the convex hull of the two slices
where that coordinate is zero or one. The corresponding column and its
complement give the two parts of the convex decomposition. In a unit box the
containment holds for every coordinate.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.3.
-/

public section

open scoped Matrix LovaszSchrijverNotation

namespace LovaszSchrijver

variable {n : ℕ}

/-- If the `j`th coordinate is nonnegative on `P`, a point of its convex hull with
`j`th coordinate zero belongs to the convex hull of that zero slice of `P`. -/
private theorem mem_convexHull_coordinate_zero_slice
    (P : Set (Fin n → ℝ))
    (j : Fin n)
    (hbound : ∀ y ∈ P, 0 ≤ y j)
    {x : Fin n → ℝ}
    (hxHull : x ∈ convexHull ℝ P)
    (hxj : x j = 0) :
    x ∈ convexHull ℝ (P ∩ {y : Fin n → ℝ | y j = 0}) := by
  let πj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hP_nonpos : P ⊆ (-πj) ⁻¹' Set.Iic (0 : ℝ) := by
    intro y hy
    simpa [πj, LinearMap.proj_apply] using neg_nonpos.mpr (hbound y hy)
  have hxHyper :
      x ∈ convexHull ℝ P ∩ (-πj) ⁻¹' ({0} : Set ℝ) := by
    refine ⟨hxHull, ?_⟩
    simp [πj, hxj]
  rw [convexHull_inter_hyperplane_eq P (-πj) (0 : ℝ) hP_nonpos] at hxHyper
  have hslice :
      P ∩ (-πj) ⁻¹' ({0} : Set ℝ) = P ∩ {y : Fin n → ℝ | y j = 0} := by
    ext y
    simp [πj]
  rw [hslice] at hxHyper
  exact hxHyper

/-- If the `j`th coordinate is at most one on `P`, a point of its convex hull with
`j`th coordinate one belongs to the convex hull of that one slice of `P`. -/
private theorem mem_convexHull_coordinate_one_slice
    (P : Set (Fin n → ℝ))
    (j : Fin n)
    (hbound : ∀ y ∈ P, y j ≤ 1)
    {x : Fin n → ℝ}
    (hxHull : x ∈ convexHull ℝ P)
    (hxj : x j = 1) :
    x ∈ convexHull ℝ (P ∩ {y : Fin n → ℝ | y j = 1}) := by
  let πj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hP_le_one : P ⊆ πj ⁻¹' Set.Iic (1 : ℝ) := by
    intro y hy
    exact hbound y hy
  have hxHyper :
      x ∈ convexHull ℝ P ∩ πj ⁻¹' ({1} : Set ℝ) := by
    refine ⟨hxHull, ?_⟩
    simp [πj, hxj]
  rw [convexHull_inter_hyperplane_eq P πj (1 : ℝ) hP_le_one] at hxHyper
  have hslice :
      P ∩ πj ⁻¹' ({1} : Set ℝ) = P ∩ {y : Fin n → ℝ | y j = 1} := by
    ext y
    simp [πj]
  rw [hslice] at hxHyper
  exact hxHyper

/-- If every point of `P` has its `j`th coordinate in `[0, 1]`, the linear
Lovász–Schrijver relaxation of `P` lies in the convex hull of its two sections at
`x j = 0` and `x j = 1`. -/
theorem subset_coordinate_lift_project_hull
    (P : Set (Fin n → ℝ)) (j : Fin n) (hbound : ∀ x ∈ P, 0 ≤ x j ∧ x j ≤ 1) :
    N(P) ⊆ coordinate_lift_project_hull P j := by
  intro x hx
  rw [mem_lovasz_schrijver_N_iff] at hx
  rcases hx with ⟨Y, hY, hcol0⟩
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hSymm, hcone0, hrest, hdiag⟩
  have hxHull : x ∈ convexHull ℝ P := by
    rw [hcol0] at hcone0
    exact mem_convexHull_of_homogenized_point_mem_homogenized_cone P hcone0
  have hsymmEntry : ∀ a b : Fin (n + 1), Y a b = Y b a := by
    intro a b
    simpa using congr_fun (congr_fun hSymm b) a
  have hY00 : Y 0 0 = 1 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point] using congr_fun hcol0 0
  have hYj0 : Y j.succ 0 = x j := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, Fin.cons_succ] using congr_fun hcol0 j.succ
  have hY0j : Y 0 j.succ = x j := by
    rw [hsymmEntry 0 j.succ]
    exact hYj0
  have hcolCone : (Y *ᵥ Pi.single j.succ 1) ∈ homogenized_cone P := by
    simpa using (hrest j).1
  have hdiffCone :
      (Y *ᵥ (Pi.single 0 1 - Pi.single j.succ 1)) ∈ homogenized_cone P := by
    simpa using (hrest j).2
  have hxj_nonneg : 0 ≤ x j := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, hY0j] using top_nonneg_of_mem_homogenizedCone hcolCone
  have hxj_le_one : x j ≤ 1 := by
    have hdiff_nonneg : 0 ≤ (Y *ᵥ (Pi.single 0 1 - Pi.single j.succ 1)) 0 :=
      top_nonneg_of_mem_homogenizedCone hdiffCone
    simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, hY00, hY0j] using hdiff_nonneg
  by_cases hxj_zero : x j = 0
  · rw [coordinate_lift_project_hull_def]
    exact
      (convexHull_mono <| by
        intro y hy
        exact Or.inl hy)
        (mem_convexHull_coordinate_zero_slice P j (fun y hy => (hbound y hy).1) hxHull hxj_zero)
  by_cases hxj_one : x j = 1
  · rw [coordinate_lift_project_hull_def]
    exact
      (convexHull_mono <| by
        intro y hy
        exact Or.inr hy)
        (mem_convexHull_coordinate_one_slice P j (fun y hy => (hbound y hy).2) hxHull hxj_one)
  · have hone_sub_nonneg : 0 ≤ 1 - x j := sub_nonneg.mpr hxj_le_one
    obtain ⟨xOne, hxOneHull, hcolEq⟩ :=
      exists_convexHull_eq_top_smul_of_mem_homogenizedCone hcolCone
    obtain ⟨xZero, hxZeroHull, hdiffEq⟩ :=
      exists_convexHull_eq_top_smul_of_mem_homogenizedCone hdiffCone
    have hdiagj : Y j.succ j.succ = Y j.succ 0 := hdiag j
    have hcolEq' :
        (Y *ᵥ Pi.single j.succ 1) = (x j) • homogenized_point xOne := by
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, hY0j] using hcolEq
    have hdiffEq' :
        (Y *ᵥ (Pi.single 0 1 - Pi.single j.succ 1)) =
          (1 - x j) • homogenized_point xZero := by
      simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, hY00, hY0j]
        using hdiffEq
    have hxOneFace : xOne j = 1 := by
      have hxj_ne_zero : x j ≠ 0 := hxj_zero
      have hcoord : x j = x j * xOne j := by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hdiagj, hYj0] using
          congr_fun hcolEq' j.succ
      have hmul : x j * (xOne j - 1) = 0 := by
        nlinarith [hcoord]
      rcases mul_eq_zero.mp hmul with hzero | hface
      · exact False.elim (hxj_ne_zero hzero)
      · linarith
    have hxZeroFace : xZero j = 0 := by
      have hcoord : 1 - x j = 0 ∨ xZero j = 0 := by
        simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hdiagj, hYj0] using
          congr_fun hdiffEq' j.succ
      rcases hcoord with hzero | hface
      · have hxj_eq_one : x j = 1 := by
          linarith
        exact False.elim (hxj_one hxj_eq_one)
      · exact hface
    have hxZeroCoord : xZero ∈ coordinate_lift_project_hull P j := by
      rw [coordinate_lift_project_hull_def]
      exact
        (convexHull_mono <| by
          intro y hy
          exact Or.inl hy)
          (mem_convexHull_coordinate_zero_slice P j (fun y hy => (hbound y hy).1) hxZeroHull hxZeroFace)
    have hxOneCoord : xOne ∈ coordinate_lift_project_hull P j := by
      rw [coordinate_lift_project_hull_def]
      exact
        (convexHull_mono <| by
          intro y hy
          exact Or.inr hy)
          (mem_convexHull_coordinate_one_slice P j (fun y hy => (hbound y hy).2) hxOneHull hxOneFace)
    have hsumCols :
        (Y *ᵥ Pi.single j.succ 1) +
            (Y *ᵥ (Pi.single 0 1 - Pi.single j.succ 1)) =
          (Y *ᵥ Pi.single 0 1) := by
      ext k
      simp [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply]
    have hcomb :
        x = (x j) • xOne + (1 - x j) • xZero := by
      have hsumVec :
          homogenized_point x =
            (x j) • homogenized_point xOne + (1 - x j) • homogenized_point xZero := by
        calc
          homogenized_point x = (Y *ᵥ Pi.single 0 1) := hcol0.symm
          _ =
              (Y *ᵥ Pi.single j.succ 1) +
                (Y *ᵥ (Pi.single 0 1 - Pi.single j.succ 1)) := by
            symm
            exact hsumCols
          _ = (x j) • homogenized_point xOne + (1 - x j) • homogenized_point xZero := by
            rw [hcolEq', hdiffEq']
      funext i
      have hcoord := congr_fun hsumVec i.succ
      simpa [homogenized_point] using hcoord
    have hconvCoord : Convex ℝ (coordinate_lift_project_hull P j) := by
      rw [coordinate_lift_project_hull_def]
      exact convex_convexHull ℝ _
    have hcombMem : (x j) • xOne + (1 - x j) • xZero ∈ coordinate_lift_project_hull P j := by
      exact hconvCoord hxOneCoord hxZeroCoord hxj_nonneg hone_sub_nonneg (by ring)
    exact hcomb ▸ hcombMem

end LovaszSchrijver

/-- Under the unit-box assumption on `P`, the one-step Lovász-Schrijver relaxation is contained
in each coordinate lift-and-project hull `(P)_{j}`. -/
theorem lovasz_schrijver_N_subset_coordinate_lift_project_hull
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n))
    (j : Fin n) :
    N(P) ⊆ coordinate_lift_project_hull P j := by
  apply LovaszSchrijver.subset_coordinate_lift_project_hull P j
  intro x hx
  simpa using (mem_prefix_unit_box_iff (Nat.le_refl n) x).1 (hP_subset hx) j
