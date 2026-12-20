/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.LiftProject
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A gap between linear Lovász–Schrijver and coordinate lift-and-project

For the part of the three-dimensional unit cube satisfying
`x₀ + 2 x₁ + 2 x₂ ≥ 3`, the point `(1 / 3, 2 / 3, 2 / 3)` belongs
to every coordinate lift-and-project hull. A single symmetric
Lovász–Schrijver matrix would have to satisfy incompatible column
constraints for this point. Thus the linear Lovász–Schrijver
relaxation is a proper subset of the full coordinate closure.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.6.
-/

public section

open scoped Matrix LovaszSchrijverNotation

namespace LovaszSchrijver.SplitGap

/-- The matrix for the seven inequalities `Ax ≥ b` defining the weighted unit-cube
polyhedron. Its first row is `(1, 2, 2)` and the remaining rows encode the box bounds. -/
@[expose] def constraintMatrix : Matrix (Fin 7) (Fin 3) ℝ :=
  !![(1 : ℝ), 2, 2;
    1, 0, 0;
    0, 1, 0;
    0, 0, 1;
    -1, 0, 0;
    0, -1, 0;
    0, 0, -1]

/-- The right-hand side `(3, 0, 0, 0, -1, -1, -1)` for the weighted inequality and
the six box constraints in the system `Ax ≥ b`. -/
@[expose] def rhs : Fin 7 → ℝ :=
  ![(3 : ℝ), 0, 0, 0, -1, -1, -1]

/-- The polyhedron `{x ∈ [0, 1]^3 | x₀ + 2 x₁ + 2 x₂ ≥ 3}`, represented by
negating both sides of the inequalities `constraintMatrix *ᵥ x ≥ rhs`. -/
@[expose] def polyhedron : Set (Fin 3 → ℝ) :=
  primal_feasible_region (-constraintMatrix) (-rhs)

/-- Membership in `polyhedron` is exactly the conjunction
`x₀ + 2 x₁ + 2 x₂ ≥ 3` and `0 ≤ x_j ≤ 1` for `j = 0, 1, 2`. -/
theorem mem_polyhedron_iff
    (x : Fin 3 → ℝ) :
    x ∈ polyhedron ↔
      3 ≤ x 0 + 2 * x 1 + 2 * x 2 ∧
        0 ≤ x 0 ∧
        0 ≤ x 1 ∧
        0 ≤ x 2 ∧
        x 0 ≤ 1 ∧
        x 1 ≤ 1 ∧
        x 2 ≤ 1 := by
  -- Rewrite the matrix presentation row-by-row into the scalar feasibility conditions.
  rw [polyhedron, mem_primal_feasible_region_iff]
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    have h6 := hx 6
    norm_num [constraintMatrix, rhs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0' : -(2 * x 1) + -x 0 + 3 ≤ 2 * x 2 := by
        simpa using h0
      nlinarith [h0']
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
  · rintro ⟨hmain, hx0_nonneg, hx1_nonneg, hx2_nonneg, hx0_le, hx1_le, hx2_le⟩
    intro i
    fin_cases i
    · have h0 : -(2 * x 1) + -x 0 + 3 ≤ 2 * x 2 := by
        nlinarith
      simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0
    · simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hx0_nonneg
    · simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hx1_nonneg
    · simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hx2_nonneg
    · simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hx0_le
    · simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hx1_le
    · simpa [constraintMatrix, rhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hx2_le

/-- The explicit counterexample polyhedron sits inside `[0, 1]^3`. -/
private lemma subset_unit_box :
    polyhedron ⊆ prefix_unit_box (Nat.le_refl 3) := by
  intro x hx
  -- Read the coordinatewise bounds directly from the explicit membership characterization.
  rcases (mem_polyhedron_iff x).1 hx with
    ⟨-, hx0_nonneg, hx1_nonneg, hx2_nonneg, hx0_le, hx1_le, hx2_le⟩
  rw [mem_prefix_unit_box_iff]
  intro j
  fin_cases j
  · simpa using And.intro hx0_nonneg hx0_le
  · simpa using And.intro hx1_nonneg hx1_le
  · simpa using And.intro hx2_nonneg hx2_le

/-- The point `(1/3, 2/3, 2/3)` separating the full coordinate lift-and-project
closure from the linear Lovász–Schrijver relaxation of the weighted unit-cube polyhedron. -/
@[expose] def separatingPoint : Fin 3 → ℝ :=
  ![(((1 : ℚ) / 3 : ℚ) : ℝ), (((2 : ℚ) / 3 : ℚ) : ℝ), (((2 : ℚ) / 3 : ℚ) : ℝ)]

/-- A feasible point with second coordinate `0` is forced onto the
zero-face vertex `(1, 0, 1)`. -/
private lemma eq_vertex_of_second_eq_zero
    {x : Fin 3 → ℝ}
    (hx : x ∈ polyhedron)
    (hx1 : x 1 = 0) :
    x = ![(1 : ℝ), 0, 1] := by
  rcases (mem_polyhedron_iff x).1 hx with
    ⟨hmain, hx0_nonneg, -, hx2_nonneg, hx0_le, -, hx2_le⟩
  have hx0_eq : x 0 = 1 := by
    nlinarith [hmain, hx2_le]
  have hx2_eq : x 2 = 1 := by
    nlinarith [hmain, hx0_le]
  funext i
  fin_cases i
  · simp [hx0_eq]
  · simp [hx1]
  · simp [hx2_eq]

/-- A feasible point with third coordinate `0` is forced onto the
zero-face vertex `(1, 1, 0)`. -/
private lemma eq_vertex_of_third_eq_zero
    {x : Fin 3 → ℝ}
    (hx : x ∈ polyhedron)
    (hx2 : x 2 = 0) :
    x = ![(1 : ℝ), 1, 0] := by
  rcases (mem_polyhedron_iff x).1 hx with
    ⟨hmain, hx0_nonneg, hx1_nonneg, -, hx0_le, hx1_le, -⟩
  have hx0_eq : x 0 = 1 := by
    nlinarith [hmain, hx1_le]
  have hx1_eq : x 1 = 1 := by
    nlinarith [hmain, hx0_le]
  funext i
  fin_cases i
  · simp [hx0_eq]
  · simp [hx1_eq]
  · simp [hx2]

/-- On the face `x 0 = 1`, feasibility implies `1 ≤ x 1 + x 2`. -/
private lemma tail_sum_ge_one_of_first_eq_one
    {x : Fin 3 → ℝ}
    (hx : x ∈ polyhedron)
    (hx0 : x 0 = 1) :
    1 ≤ x 1 + x 2 := by
  rcases (mem_polyhedron_iff x).1 hx with
    ⟨hmain, -, -, -, -, -, -⟩
  nlinarith [hmain, hx0]

/-- The point `separatingPoint` lies in every coordinate lift-and-project hull
of `polyhedron`, equivalently in its full-coordinate
lift-project closure. -/
theorem separatingPoint_mem_closure :
    separatingPoint ∈
      lift_project_closure polyhedron Finset.univ := by
  rw [mem_lift_project_closure_iff]
  intro j hj
  fin_cases j
  · -- Split on the first coordinate using feasible points on the faces `x 0 = 0` and `x 0 = 1`.
    rw [coordinate_lift_project_hull_def]
    let xZero : Fin 3 → ℝ := ![(0 : ℝ), (1 : ℝ) / 2, 1]
    let xOne : Fin 3 → ℝ := ![(1 : ℝ), 1, 0]
    have hxZero :
        xZero ∈
          polyhedron ∩ {x : Fin 3 → ℝ | x 0 = 0} := by
      refine ⟨?_, by simp [xZero]⟩
      rw [mem_polyhedron_iff]
      change
        3 ≤ (0 : ℝ) + 2 * ((1 : ℝ) / 2) + 2 * 1 ∧
          0 ≤ (0 : ℝ) ∧
          0 ≤ (1 : ℝ) / 2 ∧
          0 ≤ (1 : ℝ) ∧
          (0 : ℝ) ≤ 1 ∧
          (1 : ℝ) / 2 ≤ 1 ∧
          (1 : ℝ) ≤ 1
      norm_num
    have hxOne :
        xOne ∈
          polyhedron ∩ {x : Fin 3 → ℝ | x 0 = 1} := by
      refine ⟨?_, by simp [xOne]⟩
      rw [mem_polyhedron_iff]
      change
        3 ≤ (1 : ℝ) + 2 * (1 : ℝ) + 2 * (0 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          0 ≤ (0 : ℝ) ∧
          (1 : ℝ) ≤ 1 ∧
          (1 : ℝ) ≤ 1 ∧
          (0 : ℝ) ≤ 1
      norm_num
    have hline :
        AffineMap.lineMap xZero xOne (((1 : ℚ) / 3 : ℚ) : ℝ) =
          separatingPoint := by
      funext i
      fin_cases i <;> norm_num [AffineMap.lineMap_apply, xZero, xOne,
        separatingPoint]
    have hseg : separatingPoint ∈ segment ℝ xZero xOne := by
      rw [← hline]
      exact lineMap_mem_segment ℝ xZero xOne (by
        change ((((1 : ℚ) / 3 : ℚ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1
        norm_num)
    let S : Set (Fin 3 → ℝ) :=
      (polyhedron ∩ {x : Fin 3 → ℝ | x 0 = 0}) ∪
        (polyhedron ∩ {x : Fin 3 → ℝ | x 0 = 1})
    have hxZero' : xZero ∈ S := Or.inl hxZero
    have hxOne' : xOne ∈ S := Or.inr hxOne
    exact (segment_subset_convexHull hxZero' hxOne') hseg
  · -- Split on the second coordinate using a segment between the `x 1 = 0` and `x 1 = 1` faces.
    rw [coordinate_lift_project_hull_def]
    let xZero : Fin 3 → ℝ := ![(1 : ℝ), 0, 1]
    let xOne : Fin 3 → ℝ := ![(0 : ℝ), 1, (1 : ℝ) / 2]
    have hxZero :
        xZero ∈
          polyhedron ∩ {x : Fin 3 → ℝ | x 1 = 0} := by
      refine ⟨?_, by simp [xZero]⟩
      rw [mem_polyhedron_iff]
      change
        3 ≤ (1 : ℝ) + 2 * (0 : ℝ) + 2 * (1 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          0 ≤ (0 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          (1 : ℝ) ≤ 1 ∧
          (0 : ℝ) ≤ 1 ∧
          (1 : ℝ) ≤ 1
      norm_num
    have hxOne :
        xOne ∈
          polyhedron ∩ {x : Fin 3 → ℝ | x 1 = 1} := by
      refine ⟨?_, by simp [xOne]⟩
      rw [mem_polyhedron_iff]
      change
        3 ≤ (0 : ℝ) + 2 * (1 : ℝ) + 2 * ((1 : ℝ) / 2) ∧
          0 ≤ (0 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          0 ≤ (1 : ℝ) / 2 ∧
          (0 : ℝ) ≤ 1 ∧
          (1 : ℝ) ≤ 1 ∧
          (1 : ℝ) / 2 ≤ 1
      norm_num
    have hline :
        AffineMap.lineMap xZero xOne (((2 : ℚ) / 3 : ℚ) : ℝ) =
          separatingPoint := by
      funext i
      fin_cases i <;> norm_num [AffineMap.lineMap_apply, xZero, xOne,
        separatingPoint]
    have hseg : separatingPoint ∈ segment ℝ xZero xOne := by
      rw [← hline]
      exact lineMap_mem_segment ℝ xZero xOne (by
        change ((((2 : ℚ) / 3 : ℚ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1
        norm_num)
    let S : Set (Fin 3 → ℝ) :=
      (polyhedron ∩ {x : Fin 3 → ℝ | x 1 = 0}) ∪
        (polyhedron ∩ {x : Fin 3 → ℝ | x 1 = 1})
    have hxZero' : xZero ∈ S := Or.inl hxZero
    have hxOne' : xOne ∈ S := Or.inr hxOne
    exact (segment_subset_convexHull hxZero' hxOne') hseg
  · -- The third coordinate uses the symmetric pair of feasible face points.
    rw [coordinate_lift_project_hull_def]
    let xZero : Fin 3 → ℝ := ![(1 : ℝ), 1, 0]
    let xOne : Fin 3 → ℝ := ![(0 : ℝ), (1 : ℝ) / 2, 1]
    have hxZero :
        xZero ∈
          polyhedron ∩ {x : Fin 3 → ℝ | x 2 = 0} := by
      refine ⟨?_, by simp [xZero]⟩
      rw [mem_polyhedron_iff]
      change
        3 ≤ (1 : ℝ) + 2 * (1 : ℝ) + 2 * (0 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          0 ≤ (1 : ℝ) ∧
          0 ≤ (0 : ℝ) ∧
          (1 : ℝ) ≤ 1 ∧
          (1 : ℝ) ≤ 1 ∧
          (0 : ℝ) ≤ 1
      norm_num
    have hxOne :
        xOne ∈
          polyhedron ∩ {x : Fin 3 → ℝ | x 2 = 1} := by
      refine ⟨?_, by simp [xOne]⟩
      rw [mem_polyhedron_iff]
      change
        3 ≤ (0 : ℝ) + 2 * ((1 : ℝ) / 2) + 2 * (1 : ℝ) ∧
          0 ≤ (0 : ℝ) ∧
          0 ≤ (1 : ℝ) / 2 ∧
          0 ≤ (1 : ℝ) ∧
          (0 : ℝ) ≤ 1 ∧
          (1 : ℝ) / 2 ≤ 1 ∧
          (1 : ℝ) ≤ 1
      norm_num
    have hline :
        AffineMap.lineMap xZero xOne (((2 : ℚ) / 3 : ℚ) : ℝ) =
          separatingPoint := by
      funext i
      fin_cases i <;> norm_num [AffineMap.lineMap_apply, xZero, xOne,
        separatingPoint]
    have hseg : separatingPoint ∈ segment ℝ xZero xOne := by
      rw [← hline]
      exact lineMap_mem_segment ℝ xZero xOne (by
        change ((((2 : ℚ) / 3 : ℚ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1
        norm_num)
    let S : Set (Fin 3 → ℝ) :=
      (polyhedron ∩ {x : Fin 3 → ℝ | x 2 = 0}) ∪
        (polyhedron ∩ {x : Fin 3 → ℝ | x 2 = 1})
    have hxZero' : xZero ∈ S := Or.inl hxZero
    have hxOne' : xOne ∈ S := Or.inr hxOne
    exact (segment_subset_convexHull hxZero' hxOne') hseg

/-- The point `separatingPoint` lies in every coordinate lift-and-project hull
of `polyhedron`. -/
theorem separatingPoint_mem_coordinate_hulls :
    separatingPoint ∈
      ⋂ j : Fin 3, coordinate_lift_project_hull polyhedron j := by
  simpa [lift_project_closure_univ_eq_iInter_coordinate_lift_project_hull] using
    separatingPoint_mem_closure

/-- The complementary lifted column for the second coordinate forces the
off-diagonal entries `Y 1 2` and `Y 3 2`. -/
private lemma second_complement_entries
    {Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hY : IsLovaszSchrijverMatrix polyhedron Y)
    (hcol0 : Y *ᵥ Pi.single 0 1 = homogenized_point separatingPoint) :
    Y 1 2 = 0 ∧
      Y 3 2 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hsymm, -, hrest, hdiag⟩
  have hsymmEntry : ∀ i j : Fin 4, Y i j = Y j i := by
    intro i j
    simpa using congr_fun (congr_fun hsymm j) i
  have hconvex : Convex ℝ polyhedron := by
    simpa [polyhedron] using
      convex_primal_feasible_region
        (-constraintMatrix) (-rhs)
  have hY00 : Y 0 0 = 1 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 0
  have hY10 : Y 1 0 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 1
  have hY20 : Y 2 0 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 2
  have hY30 : Y 3 0 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 3
  have hY02 : Y 0 2 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by
    rw [hsymmEntry 0 2]
    exact hY20
  have hdiag1 : Y 2 2 = Y 2 0 := by
    simpa using hdiag (1 : Fin 3)
  have hcompCone :
      Y *ᵥ (Pi.single 0 1 - Pi.single 2 1) ∈
        homogenized_cone polyhedron := by
    simpa using (hrest (1 : Fin 3)).2
  have hcompTop :
      (Y *ᵥ (Pi.single 0 1 - Pi.single 2 1)) 0 =
        (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    norm_num [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, hY00, hY02]
  have hcompTopPos : 0 < (Y *ᵥ (Pi.single 0 1 - Pi.single 2 1)) 0 := by
    rw [hcompTop]
    norm_num
  -- Dehomogenize the complementary column and force the normalized point onto the `x₁ = 0` face.
  rcases exists_eq_smul_homogenizedPoint_of_mem_homogenizedCone hconvex hcompCone hcompTopPos with
    ⟨u, huP, huEq⟩
  have huEq' :
      Y *ᵥ (Pi.single 0 1 - Pi.single 2 1) =
        ((((1 : ℚ) / 3 : ℚ) : ℝ)) • homogenized_point u := by
    simpa [hcompTop] using huEq
  have huSecondZero : u 1 = 0 := by
    have hcoord := congr_fun huEq' (2 : Fin 4)
    change (Y *ᵥ (Pi.single 0 1 - Pi.single 2 1)) 2 =
      (((1 : ℚ) / 3 : ℚ) : ℝ) * homogenized_point u (1 : Fin 3).succ at hcoord
    rw [homogenized_point, Fin.cons_succ, Matrix.mulVec_sub] at hcoord
    simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, hdiag1, sub_self] at hcoord
    exact (mul_eq_zero.mp hcoord.symm).resolve_left (by norm_num)
  have huVertex : u = ![(1 : ℝ), 0, 1] :=
    eq_vertex_of_second_eq_zero huP huSecondZero
  rw [huVertex] at huEq'
  -- Read the two coordinates needed later from the explicit scaled vertex equality.
  have hcoord1 := congr_fun huEq' 1
  have hcoord3 := congr_fun huEq' 3
  have hY12 : Y 1 2 = 0 := by
    simp [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hY10] at hcoord1
    nlinarith
  have hY32 : Y 3 2 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    simp [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hY30] at hcoord3
    nlinarith
  exact ⟨hY12, hY32⟩

/-- The complementary lifted column for the third coordinate forces the
off-diagonal entries `Y 1 3` and `Y 2 3`. -/
private lemma third_complement_entries
    {Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hY : IsLovaszSchrijverMatrix polyhedron Y)
    (hcol0 : Y *ᵥ Pi.single 0 1 = homogenized_point separatingPoint) :
    Y 1 3 = 0 ∧
      Y 2 3 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hsymm, -, hrest, hdiag⟩
  have hsymmEntry : ∀ i j : Fin 4, Y i j = Y j i := by
    intro i j
    simpa using congr_fun (congr_fun hsymm j) i
  have hconvex : Convex ℝ polyhedron := by
    simpa [polyhedron] using
      convex_primal_feasible_region
        (-constraintMatrix) (-rhs)
  have hY00 : Y 0 0 = 1 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 0
  have hY10 : Y 1 0 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 1
  have hY20 : Y 2 0 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 2
  have hY30 : Y 3 0 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 3
  have hdiag2 : Y 3 3 = Y 3 0 := by
    simpa using hdiag (2 : Fin 3)
  have hY03 : Y 0 3 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by
    rw [hsymmEntry 0 3]
    exact hY30
  have hcompCone :
      Y *ᵥ (Pi.single 0 1 - Pi.single 3 1) ∈
        homogenized_cone polyhedron := by
    simpa using (hrest (2 : Fin 3)).2
  have hcompTop :
      (Y *ᵥ (Pi.single 0 1 - Pi.single 3 1)) 0 =
        (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    norm_num [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, hY00, hY03]
  have hcompTopPos : 0 < (Y *ᵥ (Pi.single 0 1 - Pi.single 3 1)) 0 := by
    rw [hcompTop]
    norm_num
  -- Dehomogenize the complementary column and force the normalized point onto the `x₂ = 0` face.
  rcases exists_eq_smul_homogenizedPoint_of_mem_homogenizedCone hconvex hcompCone hcompTopPos with
    ⟨u, huP, huEq⟩
  have huEq' :
      Y *ᵥ (Pi.single 0 1 - Pi.single 3 1) =
        ((((1 : ℚ) / 3 : ℚ) : ℝ)) • homogenized_point u := by
    simpa [hcompTop] using huEq
  have huThirdZero : u 2 = 0 := by
    have hcoord := congr_fun huEq' (3 : Fin 4)
    change (Y *ᵥ (Pi.single 0 1 - Pi.single 3 1)) 3 =
      (((1 : ℚ) / 3 : ℚ) : ℝ) * homogenized_point u (2 : Fin 3).succ at hcoord
    rw [homogenized_point, Fin.cons_succ, Matrix.mulVec_sub] at hcoord
    simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, hdiag2, sub_self] at hcoord
    exact (mul_eq_zero.mp hcoord.symm).resolve_left (by norm_num)
  have huVertex : u = ![(1 : ℝ), 1, 0] :=
    eq_vertex_of_third_eq_zero huP huThirdZero
  rw [huVertex] at huEq'
  -- Read the two coordinates needed later from the explicit scaled vertex equality.
  have hcoord1 := congr_fun huEq' 1
  have hcoord2 := congr_fun huEq' 2
  have hY13 : Y 1 3 = 0 := by
    simp [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hY10] at hcoord1
    nlinarith
  have hY23 : Y 2 3 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    simp [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hY20] at hcoord2
    nlinarith
  exact ⟨hY13, hY23⟩

/-- Any Lovász-Schrijver witness for the explicit point forces the
off-diagonal entries `Y 1 2`, `Y 1 3`, and `Y 2 3`. -/
private lemma forced_cross_terms
    {Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hY : IsLovaszSchrijverMatrix polyhedron Y)
    (hcol0 : Y *ᵥ Pi.single 0 1 = homogenized_point separatingPoint) :
    Y 1 2 = 0 ∧
      Y 1 3 = 0 ∧
      Y 2 3 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
  rcases second_complement_entries hY hcol0 with ⟨hY12, -⟩
  rcases third_complement_entries hY hcol0 with ⟨hY13, hY23⟩
  exact ⟨hY12, hY13, hY23⟩

/-- The lifted column for the first coordinate forces the lower bound
`1 / 3 ≤ Y 2 1 + Y 3 1`. -/
private lemma first_column_tail_sum_ge
    {Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hY : IsLovaszSchrijverMatrix polyhedron Y)
    (hcol0 : Y *ᵥ Pi.single 0 1 = homogenized_point separatingPoint) :
    (((1 : ℚ) / 3 : ℚ) : ℝ) ≤ Y 2 1 + Y 3 1 := by
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hsymm, -, hrest, hdiag⟩
  have hsymmEntry : ∀ i j : Fin 4, Y i j = Y j i := by
    intro i j
    simpa using congr_fun (congr_fun hsymm j) i
  have hconvex : Convex ℝ polyhedron := by
    simpa [polyhedron] using
      convex_primal_feasible_region
        (-constraintMatrix) (-rhs)
  have hY10 : Y 1 0 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, separatingPoint] using
      congr_fun hcol0 1
  have hY01 : Y 0 1 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    rw [hsymmEntry 0 1]
    exact hY10
  have hdiag0 : Y 1 1 = Y 1 0 := by
    simpa using hdiag (0 : Fin 3)
  have hcolCone :
      Y *ᵥ Pi.single 1 1 ∈ homogenized_cone polyhedron := by
    simpa using (hrest (0 : Fin 3)).1
  have hcolTop : (Y *ᵥ Pi.single 1 1) 0 = (((1 : ℚ) / 3 : ℚ) : ℝ) := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hY01
  have hcolTopPos : 0 < (Y *ᵥ Pi.single 1 1) 0 := by
    rw [hcolTop]
    norm_num
  -- Dehomogenize the first lifted column and use the diagonal equality to land on the face
  -- `x₀ = 1`.
  rcases exists_eq_smul_homogenizedPoint_of_mem_homogenizedCone hconvex hcolCone hcolTopPos with
    ⟨u, huP, huEq⟩
  have huEq' :
      Y *ᵥ Pi.single 1 1 =
        ((((1 : ℚ) / 3 : ℚ) : ℝ)) • homogenized_point u := by
    simpa [hcolTop] using huEq
  have huFirstOne : u 0 = 1 := by
    have hcoord := congr_fun huEq' 1
    simp [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, hdiag0, hY10] at hcoord
    nlinarith
  have htail : 1 ≤ u 1 + u 2 :=
    tail_sum_ge_one_of_first_eq_one huP huFirstOne
  -- The normalized tail coordinates are exactly `Y 2 1` and `Y 3 1` after rescaling.
  have hcoord2' : Y 2 1 = (((1 : ℚ) / 3 : ℚ) : ℝ) * u 1 := by
    have hcoord := congr_fun huEq' (2 : Fin 4)
    change (Y *ᵥ Pi.single 1 1) 2 =
      (((1 : ℚ) / 3 : ℚ) : ℝ) * homogenized_point u (1 : Fin 3).succ at hcoord
    rw [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, Fin.cons_succ] at hcoord
    exact hcoord
  have hcoord3' : Y 3 1 = (((1 : ℚ) / 3 : ℚ) : ℝ) * u 2 := by
    have hcoord := congr_fun huEq' (3 : Fin 4)
    change (Y *ᵥ Pi.single 1 1) 3 =
      (((1 : ℚ) / 3 : ℚ) : ℝ) * homogenized_point u (2 : Fin 3).succ at hcoord
    rw [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point, Fin.cons_succ] at hcoord
    exact hcoord
  nlinarith

/-- The point `separatingPoint` does not belong to the Lovasz-Schrijver
relaxation of `polyhedron`. -/
theorem separatingPoint_not_mem_N :
    separatingPoint ∉
      N(polyhedron) := by
  intro hx
  rw [mem_lovasz_schrijver_N_iff] at hx
  rcases hx with ⟨Y, hY, hcol0⟩
  rcases forced_cross_terms hY hcol0 with
    ⟨hY12, hY13, -⟩
  have hlower := first_column_tail_sum_ge hY hcol0
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hsymm, -, -, -⟩
  have hsymmEntry : ∀ i j : Fin 4, Y i j = Y j i := by
    intro i j
    simpa using congr_fun (congr_fun hsymm j) i
  have hY21 : Y 2 1 = 0 := by
    rw [hsymmEntry 2 1]
    exact hY12
  have hY31 : Y 3 1 = 0 := by
    rw [hsymmEntry 3 1]
    exact hY13
  -- The first-column lower bound contradicts the forced vanishing of both tail entries.
  nlinarith

/-- Every point of the one-step Lovász-Schrijver relaxation already
lies in each coordinate lift-and-project hull of the explicit counterexample polyhedron. -/
private lemma mem_coordinate_hull_of_mem_N
    {x : Fin 3 → ℝ}
    (hx : x ∈ N(polyhedron))
    (j : Fin 3) :
    x ∈ coordinate_lift_project_hull polyhedron j := by
  exact LovaszSchrijver.subset_coordinate_lift_project_hull
    polyhedron j
    (fun y hy ↦ (mem_prefix_unit_box_iff (Nat.le_refl 3) y).1
      (subset_unit_box hy) j) hx

/-- The one-step Lovász-Schrijver relaxation of the explicit
counterexample polyhedron is contained in its full-coordinate lift-project closure. -/
private lemma N_subset_closure :
    N(polyhedron) ⊆
      lift_project_closure polyhedron Finset.univ := by
  intro x hx
  rw [mem_lift_project_closure_iff]
  intro j hj
  exact mem_coordinate_hull_of_mem_N hx j

/-- For the explicit polyhedron
`P = {x ∈ [0, 1]^3 | x₀ + 2 x₁ + 2 x₂ ≥ 3}`, encoded by
`constraintMatrix` and `rhs`, the
Lovasz-Schrijver relaxation `N(P)` is strictly contained in the full-coordinate
lift-project closure of `P`. -/
theorem N_ssubset_closure :
    N(polyhedron) ⊂
      lift_project_closure polyhedron Finset.univ := by
  refine ⟨N_subset_closure, ?_⟩
  intro hclosure
  exact separatingPoint_not_mem_N
    (hclosure separatingPoint_mem_closure)

/-- For the explicit polyhedron
`P = {x ∈ [0, 1]^3 | x₀ + 2 x₁ + 2 x₂ ≥ 3}`, encoded by
`constraintMatrix` and `rhs`, the inclusion
`N(P) ⊆ ⋂_{j=1}^3 conv ((P ∩ {x_j = 0}) ∪ (P ∩ {x_j = 1}))` is strict. -/
theorem N_ssubset_coordinate_hulls :
    N(polyhedron) ⊂
      ⋂ j : Fin 3, coordinate_lift_project_hull polyhedron j := by
  simpa [lift_project_closure_univ_eq_iInter_coordinate_lift_project_hull] using
    N_ssubset_closure

end LovaszSchrijver.SplitGap
