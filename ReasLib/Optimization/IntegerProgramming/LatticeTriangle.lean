/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Triangle
public import ReasLib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Notation
public import ReasLib.Optimization.IntegerProgramming.LatticeFree

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


public import ReasLib.LinearAlgebra.TriangleDeterminant
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The axis triangle and empty lattice triangles

The convex hull of `(0, 0)`, `(2, 0)`, and `(0, 2)` is the part of the
nonnegative quadrant where the coordinate sum is at most two. It has
no interior lattice points, and the three edge midpoints certify
maximal lattice-freeness.

For a nondegenerate triangle with integer vertices, if its closed
convex hull contains only those three lattice points, the absolute
determinant of its two edge vectors from a common vertex is one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.2.
-/

open scoped BigOperators Matrix

public section

namespace ReasLib.Optimization.IntegerProgramming.LatticeTriangle

/-- The right triangle formed by the convex hull of `(0, 0)`, `(2, 0)`, and `(0, 2)`. -/
@[expose] def axisTriangle : Set (Fin 2 → ℝ) :=
  convexHull ℝ
    (Set.range fun i : Fin 3 ↦
      match i.1 with
      | 0 => ![(0 : ℝ), 0]
      | 1 => ![2, 0]
      | _ => ![0, 2])

/-- The axis triangle is the convex hull of the ordered vertices `(0, 0)`, `(2, 0)`, and `(0, 2)`. -/
theorem axisTriangle_eq_convexHull :
    axisTriangle =
      convexHull ℝ
        (Set.range fun i : Fin 3 ↦
          match i.1 with
          | 0 => ![(0 : ℝ), 0]
          | 1 => ![2, 0]
          | _ => ![0, 2]) :=
  rfl

/-- The ordered simplex of the maximal lattice-free axis triangle, with vertices `(0, 0)`, `(2, 0)`, and
`(0, 2)`. -/
@[expose] def axisSimplex : Affine.Triangle ℝ (Fin 2 → ℝ) :=
  ⟨![(![(0 : ℝ), 0] : (Fin 2 → ℝ)), ![2, 0], ![0, 2]], by
    -- The first two vertices lie on the horizontal affine line through `(0, 0)` and `(2, 0)`.
    -- The third vertex has second coordinate `2`, so it cannot lie on that line.
    refine
      affineIndependent_of_ne_of_mem_of_mem_of_notMem
        (s := affineSpan ℝ ({(![(0 : ℝ), 0] : (Fin 2 → ℝ)), ![2, 0]} : Set (Fin 2 → ℝ))) ?_ ?_ ?_ ?_
    · simp
    · exact left_mem_affineSpan_pair ℝ (![(0 : ℝ), 0] : (Fin 2 → ℝ)) ![2, 0]
    · exact right_mem_affineSpan_pair ℝ (![(0 : ℝ), 0] : (Fin 2 → ℝ)) ![2, 0]
    · intro hline
      rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline with ⟨r, hr⟩
      have hcoord :
          AffineMap.lineMap (![(0 : ℝ), 0] : (Fin 2 → ℝ)) ![2, 0] r 1 = (![0, 2] : (Fin 2 → ℝ)) 1 := by
        simpa using congrFun hr 1
      norm_num [AffineMap.lineMap_apply_module] at hcoord
  ⟩

/-- The closed interior of the ordered axis simplex is the axis triangle. -/
theorem hasTriangleVertices_axisTriangle : has_triangle_vertices axisTriangle axisSimplex := by
  have hpoints : (fun i : Fin 3 ↦
      match i.1 with
      | 0 => ![(0 : ℝ), 0]
      | 1 => ![2, 0]
      | _ => ![0, 2]) = axisSimplex.points := by
    funext i
    fin_cases i <;> rfl
  rw [has_triangle_vertices, axisTriangle_eq_convexHull, hpoints,
    Affine.Simplex.convexHull_eq_closedInterior]

/-- The axis triangle consists of the points satisfying `0 ≤ x 0`, `0 ≤ x 1`, and `x 0 + x 1 ≤ 2`. -/
lemma axisTriangle_eq_halfspaces :
    axisTriangle =
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} := by
  let verts : Fin 3 → Fin 2 → ℝ := fun i ↦
    match i.1 with
    | 0 => ![(0 : ℝ), 0]
    | 1 => ![2, 0]
    | _ => ![0, 2]
  ext x
  change x ∈ convexHull ℝ (Set.range verts) ↔
    x ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)}
  constructor
  · intro hx
    -- Every vertex already satisfies the three defining inequalities, and the standard triangle
    -- is convex, so the whole convex hull stays inside it.
    refine (convexHull_min ?_ ?_) hx
    · intro y hy
      rcases hy with ⟨i, rfl⟩
      fin_cases i <;> simp [verts]
    · intro y hy z hz a b ha hb hab
      rcases hy with ⟨hy0, hy1, hysum⟩
      rcases hz with ⟨hz0, hz1, hzsum⟩
      refine ⟨?_, ?_, ?_⟩
      · have h0 : 0 ≤ a * y 0 + b * z 0 := by
          nlinarith
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
          using h0
      · have h1 : 0 ≤ a * y 1 + b * z 1 := by
          nlinarith
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
          using h1
      · have hsum' : a * (y 0 + y 1) + b * (z 0 + z 1) ≤ 2 := by
          nlinarith
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, mul_comm, mul_left_comm,
          mul_assoc, add_assoc, add_left_comm, add_comm] using hsum'
  · intro hx
    let w : Fin 3 → ℝ := ![1 - (x 0 + x 1) / 2, x 0 / 2, x 1 / 2]
    have hw_nonneg : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i hi
      rcases hx with ⟨hx0, hx1, hxsum⟩
      fin_cases i <;> simp [w] <;> linarith
    have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      ring
    -- The explicit barycentric coordinates reconstruct `x`, so `x` lies in the convex hull of
    -- the three displayed vertices.
    rw [convexHull_eq]
    refine ⟨Fin 3, Finset.univ, w, verts, hw_nonneg, hw_sum, ?_, ?_⟩
    · intro i hi
      exact ⟨i, rfl⟩
    · rw [Finset.centerMass_eq_of_sum_1 (t := Finset.univ) (w := w) (z := verts) hw_sum]
      ext i
      fin_cases i <;> simp [w, verts, Fin.sum_univ_three]

/-- A point lies in the interior of the axis triangle exactly when its three facet inequalities
are strict. -/
lemma mem_interior_axisTriangle_iff
    (x : Fin 2 → ℝ) :
    x ∈ interior axisTriangle ↔
      0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < (2 : ℝ) := by
  rw [axisTriangle_eq_halfspaces]
  constructor
  · intro hx
    -- Small perturbations inside an interior neighborhood force each defining inequality to hold
    -- strictly.
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hεpos, hεsubset⟩
    let y0 : Fin 2 → ℝ := ![x 0 - ε / 2, x 1]
    let y1 : Fin 2 → ℝ := ![x 0, x 1 - ε / 2]
    let ys : Fin 2 → ℝ := ![x 0 + ε / 4, x 1 + ε / 4]
    have hy0_ball : y0 ∈ Metric.ball x ε := by
      have hhalf : ε / 2 < ε := by linarith
      rw [Metric.mem_ball, dist_pi_lt_iff]
      · intro i
        fin_cases i
        · calc
            dist (y0 0) (x 0) = ε / 2 := by
              have hneg : -(ε / 2 : ℝ) < 0 := by linarith
              dsimp [y0]
              rw [Real.dist_eq]
              calc
                |x 0 - ε / 2 - x 0| = |-(ε / 2 : ℝ)| := by ring_nf
                _ = -(-(ε / 2 : ℝ)) := abs_of_neg hneg
                _ = ε / 2 := by ring
            _ < ε := hhalf
        · simpa [y0, Real.dist_eq] using hεpos
      · exact hεpos
    have hy1_ball : y1 ∈ Metric.ball x ε := by
      have hhalf : ε / 2 < ε := by linarith
      rw [Metric.mem_ball, dist_pi_lt_iff]
      · intro i
        fin_cases i
        · simpa [y1, Real.dist_eq] using hεpos
        · calc
            dist (y1 1) (x 1) = ε / 2 := by
              have hneg : -(ε / 2 : ℝ) < 0 := by linarith
              dsimp [y1]
              rw [Real.dist_eq]
              calc
                |x 1 - ε / 2 - x 1| = |-(ε / 2 : ℝ)| := by ring_nf
                _ = -(-(ε / 2 : ℝ)) := abs_of_neg hneg
                _ = ε / 2 := by ring
            _ < ε := hhalf
      · exact hεpos
    have hys_ball : ys ∈ Metric.ball x ε := by
      have hquarter : ε / 4 < ε := by linarith
      have hquarter_abs : |ε / 4| < ε := by
        rwa [abs_of_pos (show 0 < ε / 4 by linarith)]
      rw [Metric.mem_ball, dist_pi_lt_iff]
      · intro i
        fin_cases i <;> simpa [ys, Real.dist_eq, abs_div, abs_of_pos hεpos] using hquarter_abs
      · exact hεpos
    have hy0_mem :
        y0 ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} :=
      hεsubset hy0_ball
    have hy1_mem :
        y1 ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} :=
      hεsubset hy1_ball
    have hys_mem :
        ys ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} :=
      hεsubset hys_ball
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ x 0 - ε / 2 := hy0_mem.1
      linarith
    · have : 0 ≤ x 1 - ε / 2 := hy1_mem.2.1
      linarith
    · have : x 0 + ε / 4 + (x 1 + ε / 4) ≤ (2 : ℝ) := hys_mem.2.2
      linarith
  · rintro ⟨hx0, hx1, hxsum⟩
    let ε : ℝ := min (x 0 / 2) (min (x 1 / 2) ((2 - x 0 - x 1) / 2))
    have hε0 : ε ≤ x 0 / 2 := by
      exact min_le_left _ _
    have hε1 : ε ≤ x 1 / 2 := by
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hεsum : ε ≤ (2 - x 0 - x 1) / 2 := by
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hεpos : 0 < ε := by
      -- The minimum of the three positive margins stays positive.
      refine lt_min ?_ ?_
      · linarith
      · refine lt_min ?_ ?_ <;> linarith
    -- A small enough metric ball preserves all three strict inequalities.
    refine mem_interior_iff_mem_nhds.2 <| Metric.mem_nhds_iff.2 ⟨ε, hεpos, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff] at hy
    · have hy0_abs : |y 0 - x 0| < ε := by
        simpa only [Real.dist_eq] using hy 0
      have hy1_abs : |y 1 - x 1| < ε := by
        simpa only [Real.dist_eq] using hy 1
      have hy0_lower : x 0 - ε < y 0 := by
        have h := abs_lt.mp hy0_abs
        linarith
      have hy1_lower : x 1 - ε < y 1 := by
        have h := abs_lt.mp hy1_abs
        linarith
      have hy0_upper : y 0 < x 0 + ε := by
        have h := abs_lt.mp hy0_abs
        linarith
      have hy1_upper : y 1 < x 1 + ε := by
        have h := abs_lt.mp hy1_abs
        linarith
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · exact hεpos

/-- The axis triangle with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)` is lattice-free. -/
theorem axisTriangle_is_lattice_free :
    is_lattice_free axisTriangle := by
  rw [is_lattice_free_iff]
  intro z hz
  rcases (mem_interior_axisTriangle_iff (Int.cast ∘ z)).1 hz with
    ⟨hz0, hz1, hzsum⟩
  -- Two positive integer coordinates force their sum to be at least `2`, contradicting the
  -- strict interior inequality.
  have hz0_real : (0 : ℝ) < (z 0 : ℝ) := by
    simpa using hz0
  have hz1_real : (0 : ℝ) < (z 1 : ℝ) := by
    simpa using hz1
  have hz0_int : 0 < z 0 := by
    exact_mod_cast hz0_real
  have hz1_int : 0 < z 1 := by
    exact_mod_cast hz1_real
  have hsum_ge_int : (2 : ℤ) ≤ z 0 + z 1 := by
    linarith
  have hsum_ge : (2 : ℝ) ≤ ((z 0 : ℝ) + (z 1 : ℝ)) := by
    exact_mod_cast hsum_ge_int
  have hzsum_real : ((z 0 : ℝ) + (z 1 : ℝ)) < 2 := by
    simpa using hzsum
  linarith

/-- The three boundary lattice points of the axis triangle, in the order
`(1, 0)`, `(0, 1)`, and `(1, 1)`, viewed as real vectors. -/
@[expose] def boundaryPoint : Fin 3 → (Fin 2 → ℝ) :=
  fun i ↦
    match i.1 with
    | 0 => ![(1 : ℝ), 0]
    | 1 => ![0, (1 : ℝ)]
    | _ => ![(1 : ℝ), 1]

/-- Expanding `boundaryPoint` recovers the three displayed boundary lattice
points. -/
theorem boundaryPoint_apply
    (i : Fin 3) :
    boundaryPoint i =
      match i.1 with
      | 0 => ![(1 : ℝ), 0]
      | 1 => ![0, (1 : ℝ)]
      | _ => ![(1 : ℝ), 1] :=
  rfl

/-- The three real boundary points have canonical representatives in `ℤ²`. -/
@[expose] def boundaryIntegerPoint : Fin 3 → (Fin 2 → ℤ) :=
  fun i ↦
    match i.1 with
    | 0 => ![1, 0]
    | 1 => ![0, 1]
    | _ => ![1, 1]

/-- Casting a canonical integer representative gives the corresponding real boundary point. -/
lemma cast_boundaryIntegerPoint (i : Fin 3) :
    (Int.cast ∘ boundaryIntegerPoint i : Fin 2 → ℝ) =
      boundaryPoint i := by
  -- Both coordinates agree in each of the three finite cases.
  ext j
  fin_cases i
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Function.comp_def, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Function.comp_def, Matrix.vecHead, Matrix.vecTail]
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Function.comp_def, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Function.comp_def, Matrix.vecHead, Matrix.vecTail]
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Function.comp_def, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Function.comp_def, Matrix.vecHead, Matrix.vecTail]

/-- Each displayed boundary point belongs to the triangle. -/
lemma boundaryPoint_mem_axisTriangle (i : Fin 3) :
    boundaryPoint i ∈ axisTriangle := by
  -- Substitute the three points into the facet description.
  rw [axisTriangle_eq_halfspaces]
  fin_cases i
  · norm_num [boundaryPoint, Matrix.vecHead, Matrix.vecTail]
  · norm_num [boundaryPoint, Matrix.vecHead, Matrix.vecTail]
  · norm_num [boundaryPoint, Matrix.vecHead, Matrix.vecTail]

/-- Crossing the first coordinate facet admits a positive push-off from `(0,1)` into the triangle. -/
private lemma exists_firstFacet_pushOff_mem_interior
    (x : Fin 2 → ℝ) (hx : x 0 < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (![0, 1] + δ • (![0, 1] - x) : Fin 2 → ℝ) ∈ interior axisTriangle := by
  let C : ℝ := |x 1 - 1| + |1 - x 0 - x 1| + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ, hδ, (mem_interior_axisTriangle_iff _).2 ?_⟩
  have hcoordBound : x 1 - 1 ≤ C := by
    have h := le_abs_self (x 1 - 1)
    have hnonneg := abs_nonneg (1 - x 0 - x 1)
    dsimp [C]
    linarith
  have hsumBound : 1 - x 0 - x 1 ≤ C := by
    have h := le_abs_self (1 - x 0 - x 1)
    have hnonneg := abs_nonneg (x 1 - 1)
    dsimp [C]
    linarith
  have hcoordSmall : δ * (x 1 - 1) < 1 := by
    calc
      δ * (x 1 - 1) ≤ δ * C := mul_le_mul_of_nonneg_left hcoordBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  have hsumSmall : δ * (1 - x 0 - x 1) < 1 := by
    calc
      δ * (1 - x 0 - x 1) ≤ δ * C := mul_le_mul_of_nonneg_left hsumBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  -- The crossed facet is strict, and the small step preserves the other two strict margins.
  norm_num [Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Crossing the second coordinate facet admits a positive push-off from `(1,0)` into the triangle. -/
private lemma exists_secondFacet_pushOff_mem_interior
    (x : Fin 2 → ℝ) (hx : x 1 < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (![1, 0] + δ • (![1, 0] - x) : Fin 2 → ℝ) ∈ interior axisTriangle := by
  let C : ℝ := |x 0 - 1| + |1 - x 0 - x 1| + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ, hδ, (mem_interior_axisTriangle_iff _).2 ?_⟩
  have hcoordBound : x 0 - 1 ≤ C := by
    have h := le_abs_self (x 0 - 1)
    have hnonneg := abs_nonneg (1 - x 0 - x 1)
    dsimp [C]
    linarith
  have hsumBound : 1 - x 0 - x 1 ≤ C := by
    have h := le_abs_self (1 - x 0 - x 1)
    have hnonneg := abs_nonneg (x 0 - 1)
    dsimp [C]
    linarith
  have hcoordSmall : δ * (x 0 - 1) < 1 := by
    calc
      δ * (x 0 - 1) ≤ δ * C := mul_le_mul_of_nonneg_left hcoordBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  have hsumSmall : δ * (1 - x 0 - x 1) < 1 := by
    calc
      δ * (1 - x 0 - x 1) ≤ δ * C := mul_le_mul_of_nonneg_left hsumBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  -- The crossed facet is strict, and the small step preserves the other two strict margins.
  norm_num [Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Crossing the diagonal facet admits a positive push-off from `(1,1)` into the triangle. -/
private lemma exists_diagonalFacet_pushOff_mem_interior
    (x : Fin 2 → ℝ) (hx : 2 < x 0 + x 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (![1, 1] + δ • (![1, 1] - x) : Fin 2 → ℝ) ∈ interior axisTriangle := by
  let C : ℝ := |x 0 - 1| + |x 1 - 1| + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ, hδ, (mem_interior_axisTriangle_iff _).2 ?_⟩
  have hfirstBound : x 0 - 1 ≤ C := by
    have h := le_abs_self (x 0 - 1)
    have hnonneg := abs_nonneg (x 1 - 1)
    dsimp [C]
    linarith
  have hsecondBound : x 1 - 1 ≤ C := by
    have h := le_abs_self (x 1 - 1)
    have hnonneg := abs_nonneg (x 0 - 1)
    dsimp [C]
    linarith
  have hfirstSmall : δ * (x 0 - 1) < 1 := by
    calc
      δ * (x 0 - 1) ≤ δ * C := mul_le_mul_of_nonneg_left hfirstBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  have hsecondSmall : δ * (x 1 - 1) < 1 := by
    calc
      δ * (x 1 - 1) ≤ δ * C := mul_le_mul_of_nonneg_left hsecondBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  -- The diagonal inequality improves automatically; smallness keeps both coordinates positive.
  norm_num [Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- The right triangle with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)` is maximal lattice-free. -/
theorem axisTriangle_is_maximal_lattice_free :
    is_maximal_lattice_free axisTriangle := by
  rw [is_maximal_lattice_free_iff]
  refine ⟨convex_convexHull ℝ _, axisTriangle_is_lattice_free, ?_⟩
  intro L hBL hLconv hLfree
  apply Set.Subset.antisymm
  · intro x hxL
    by_contra hxB
    rw [axisTriangle_eq_halfspaces] at hxB
    by_cases hx0 : 0 ≤ x 0
    · by_cases hx1 : 0 ≤ x 1
      · have hxsum : 2 < x 0 + x 1 := by
          by_contra h
          exact hxB ⟨hx0, hx1, le_of_not_gt h⟩
        obtain ⟨δ, hδ, hpush⟩ :=
          exists_diagonalFacet_pushOff_mem_interior x hxsum
        have hpushL := interior_mono hBL hpush
        have hzL : (![1, 1] : Fin 2 → ℝ) ∈ interior L :=
          Convex.mem_interior_of_add_smul_sub_mem_interior hLconv hxL hδ hpushL
        have hzNot := (is_lattice_free_iff.mp hLfree) (![1, 1] : Fin 2 → ℤ)
        have hcast : (Int.cast ∘ (![1, 1] : Fin 2 → ℤ) : Fin 2 → ℝ) = (![1, 1] : Fin 2 → ℝ) := by
          ext j
          fin_cases j
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
        rw [hcast] at hzNot
        exact hzNot hzL
      · have hx1' : x 1 < 0 := lt_of_not_ge hx1
        obtain ⟨δ, hδ, hpush⟩ :=
          exists_secondFacet_pushOff_mem_interior x hx1'
        have hpushL := interior_mono hBL hpush
        have hzL : (![1, 0] : Fin 2 → ℝ) ∈ interior L :=
          Convex.mem_interior_of_add_smul_sub_mem_interior hLconv hxL hδ hpushL
        have hzNot := (is_lattice_free_iff.mp hLfree) (![1, 0] : Fin 2 → ℤ)
        have hcast : (Int.cast ∘ (![1, 0] : Fin 2 → ℤ) : Fin 2 → ℝ) = (![1, 0] : Fin 2 → ℝ) := by
          ext j
          fin_cases j
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
        rw [hcast] at hzNot
        exact hzNot hzL
    · have hx0' : x 0 < 0 := lt_of_not_ge hx0
      obtain ⟨δ, hδ, hpush⟩ :=
        exists_firstFacet_pushOff_mem_interior x hx0'
      have hpushL := interior_mono hBL hpush
      have hzL : (![0, 1] : Fin 2 → ℝ) ∈ interior L :=
        Convex.mem_interior_of_add_smul_sub_mem_interior hLconv hxL hδ hpushL
      have hzNot := (is_lattice_free_iff.mp hLfree) (![0, 1] : Fin 2 → ℤ)
      have hcast : (Int.cast ∘ (![0, 1] : Fin 2 → ℤ) : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) := by
        ext j
        fin_cases j
        · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
        · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
      rw [hcast] at hzNot
      exact hzNot hzL
  · exact hBL

end ReasLib.Optimization.IntegerProgramming.LatticeTriangle



open scoped Pointwise Matrix

/-- An empty normalized lattice triangle with base `(0,0)`--`(1,0)`
has height one. -/
private lemma LatticeTriangle.normalized_height_eq_one
    (c H : ℤ)
    (hH : 0 < H)
    (honly : ∀ p : Fin 2 → ℤ,
      (Int.cast ∘ p : (Fin 2 → ℝ)) ∈
          convexHull ℝ (Set.range ![
            (fun _ : Fin 2 ↦ (0 : ℝ)),
            ![(1 : ℝ), 0],
            ![(c : ℝ), (H : ℝ)]]) →
        p = (fun _ : Fin 2 ↦ 0) ∨ p = ![(1 : ℤ), 0] ∨ p = ![c, H]) :
    H = 1 := by
  by_contra hHne
  have hHtwo : 2 ≤ H := by omega
  let q : ℤ := c / H
  let r : ℤ := c % H
  let X : ℤ := if r = 0 then q else q + 1
  let A : ℝ := (X : ℝ) - (c : ℝ) / (H : ℝ)
  let B : ℝ := 1 / (H : ℝ)
  have hHreal : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hrNonneg : 0 ≤ r := by
    exact Int.emod_nonneg c (ne_of_gt hH)
  have hrLt : r < H := by
    exact Int.emod_lt_of_pos c hH
  have hcDecomp : r + H * q = c := by
    simpa [q, r] using Int.emod_add_mul_ediv c H
  have hA_nonneg : 0 ≤ A := by
    by_cases hrZero : r = 0
    · have hcq : c = H * q := by omega
      have hAeq : A = 0 := by
        simp only [A, X, ite_eq_left hrZero]
        rw [hcq]
        field_simp
        push_cast
        ring
      rw [hAeq]
    · have hrPos : 0 < r := lt_of_le_of_ne hrNonneg (Ne.symm hrZero)
      have hformula : A = ((H - r : ℤ) : ℝ) / (H : ℝ) := by
        simp only [A, X, ite_eq_right hrZero]
        apply (eq_div_iff hHreal.ne').2
        have hcReal : (r : ℝ) + (H : ℝ) * (q : ℝ) = (c : ℝ) := by
          exact_mod_cast hcDecomp
        field_simp
        push_cast
        nlinarith
      rw [hformula]
      positivity
  have hB_pos : 0 < B := by
    exact one_div_pos.mpr hHreal
  have hAB_le : A + B ≤ 1 := by
    by_cases hrZero : r = 0
    · have hcq : c = H * q := by omega
      have hAeq : A = 0 := by
        simp only [A, X, ite_eq_left hrZero]
        rw [hcq]
        field_simp
        push_cast
        ring
      rw [hAeq]
      simp only [zero_add, B]
      apply (div_le_iff₀ hHreal).2
      have hHone : (1 : ℤ) ≤ H := by omega
      have hHoneReal : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHone
      simpa using hHoneReal
    · have hrOne : 1 ≤ r := by omega
      have hformula : A = ((H - r : ℤ) : ℝ) / (H : ℝ) := by
        simp only [A, X, ite_eq_right hrZero]
        apply (eq_div_iff hHreal.ne').2
        have hcReal : (r : ℝ) + (H : ℝ) * (q : ℝ) = (c : ℝ) := by
          exact_mod_cast hcDecomp
        field_simp
        push_cast
        nlinarith
      rw [hformula]
      have hrOneReal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrOne
      simp only [B]
      rw [← add_div]
      apply (div_le_iff₀ hHreal).2
      push_cast
      linarith
  let vertices : Fin 3 → (Fin 2 → ℝ) := ![
    (fun _ : Fin 2 ↦ (0 : ℝ)),
    ![(1 : ℝ), 0],
    ![(c : ℝ), (H : ℝ)]]
  let weights : Fin 3 → ℝ := ![1 - A - B, A, B]
  let p : Fin 2 → ℤ := ![X, 1]
  have hweights_nonneg : ∀ i, 0 ≤ weights i := by
    intro i
    fin_cases i
    · change 0 ≤ 1 - A - B
      linarith
    · change 0 ≤ A
      exact hA_nonneg
    · change 0 ≤ B
      exact hB_pos.le
  have hweights_sum : ∑ i, weights i = 1 := by
    simp [weights, Fin.sum_univ_three]
    ring
  have hcombination :
      Finset.univ.affineCombination ℝ vertices weights = (Int.cast ∘ p : (Fin 2 → ℝ)) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hweights_sum]
    funext k
    fin_cases k <;>
      simp [vertices, weights, p, Fin.sum_univ_three, smul_eq_mul, A, B] <;>
      field_simp <;>
      nlinarith [show ((r : ℤ) : ℝ) + (H : ℝ) * (q : ℝ) = (c : ℝ) by
        exact_mod_cast hcDecomp]
  have hpHull :
      (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ convexHull ℝ (Set.range vertices) := by
    rw [← hcombination]
    exact affineCombination_mem_convexHull
      (s := Finset.univ) (fun i _ ↦ hweights_nonneg i) (by simpa using hweights_sum)
  rcases honly p (by simpa [vertices] using hpHull) with hp0 | hp1 | hp2
  · have hpSecond := congrFun hp0 1
    norm_num [p] at hpSecond
  · have hpSecond := congrFun hp1 1
    norm_num [p] at hpSecond
  · have hpSecond := congrFun hp2 1
    norm_num [p] at hpSecond
    omega

/-- If the closed hull of three lattice vertices contains no other lattice point, their positive
integer determinant is one. -/
lemma LatticeTriangle.intDet_eq_one_of_pos
    (a b c : Fin 2 → ℤ)
    (hdetPos :
      0 < (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
    (honly : ∀ p : Fin 2 → ℤ,
      (Int.cast ∘ p : (Fin 2 → ℝ)) ∈
          convexHull ℝ (Set.range ![
            (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ))]) →
        p = a ∨ p = b ∨ p = c) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 1 := by
  let d₀ : ℤ := b 0 - a 0
  let d₁ : ℤ := b 1 - a 1
  let D : ℤ := d₀ * (c 1 - a 1) - d₁ * (c 0 - a 0)
  have hbaseNonzero : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hDzero : D = 0 := by simp [D, hzero.1, hzero.2]
    exact (ne_of_gt hdetPos) (by simpa [D, d₀, d₁] using hDzero)
  let g : ℕ := Int.gcd d₀ d₁
  have hgPos : 0 < g := by
    rw [Nat.pos_iff_ne_zero]
    intro hgZero
    rcases Int.gcd_eq_zero_iff.mp hgZero with ⟨hd₀, hd₁⟩
    exact hbaseNonzero.elim (fun h ↦ h hd₀) (fun h ↦ h hd₁)
  have hgEqOne : g = 1 := by
    by_contra hgNe
    have hgTwo : 2 ≤ g := by omega
    have hgIntPos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hgPos
    have hgRealPos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgPos
    have hd₀mul : (g : ℤ) * (d₀ / (g : ℤ)) = d₀ := by
      rw [mul_comm]
      exact Int.ediv_mul_cancel (Int.gcd_dvd_left d₀ d₁)
    have hd₁mul : (g : ℤ) * (d₁ / (g : ℤ)) = d₁ := by
      rw [mul_comm]
      exact Int.ediv_mul_cancel (Int.gcd_dvd_right d₀ d₁)
    have hd₀div : ((d₀ / (g : ℤ) : ℤ) : ℝ) = (d₀ : ℝ) / (g : ℝ) := by
      apply (eq_div_iff (ne_of_gt hgRealPos)).2
      exact_mod_cast (by simpa [mul_comm] using hd₀mul)
    have hd₁div : ((d₁ / (g : ℤ) : ℤ) : ℝ) = (d₁ : ℝ) / (g : ℝ) := by
      apply (eq_div_iff (ne_of_gt hgRealPos)).2
      exact_mod_cast (by simpa [mul_comm] using hd₁mul)
    let q : Fin 2 → ℤ := ![a 0 + d₀ / (g : ℤ), a 1 + d₁ / (g : ℤ)]
    have hqLine :
        (Int.cast ∘ q : (Fin 2 → ℝ)) =
          AffineMap.lineMap (Int.cast ∘ a : (Fin 2 → ℝ)) (Int.cast ∘ b : (Fin 2 → ℝ))
            (1 / (g : ℝ)) := by
      funext k
      fin_cases k
      · simp [q, d₀, hd₀div, AffineMap.lineMap_apply_module]
        ring
      · simp [q, d₁, hd₁div, AffineMap.lineMap_apply_module]
        ring
    have ht : (1 / (g : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · positivity
      · apply (div_lt_one hgRealPos).2
        exact_mod_cast (show 1 < g by omega)
    have hqOpen :
        (Int.cast ∘ q : (Fin 2 → ℝ)) ∈
          openSegment ℝ (Int.cast ∘ a : (Fin 2 → ℝ)) (Int.cast ∘ b : (Fin 2 → ℝ)) := by
      rw [hqLine]
      exact lineMap_mem_openSegment (𝕜 := ℝ) (Int.cast ∘ a : (Fin 2 → ℝ)) (Int.cast ∘ b : (Fin 2 → ℝ)) ht
    have hqHull :
        (Int.cast ∘ q : (Fin 2 → ℝ)) ∈
          convexHull ℝ (Set.range ![
            (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ))]) := by
      apply segment_subset_convexHull (s := Set.range ![
        (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ))])
        (Set.mem_range_self 0) (Set.mem_range_self 1)
      exact openSegment_subset_segment ℝ _ _ hqOpen
    have habReal : (Int.cast ∘ a : (Fin 2 → ℝ)) ≠ (Int.cast ∘ b : (Fin 2 → ℝ)) := by
      intro hab
      apply hbaseNonzero.elim
      · intro hd₀ne
        apply hd₀ne
        have hcoord := congrFun hab 0
        change (a 0 : ℝ) = (b 0 : ℝ) at hcoord
        exact sub_eq_zero.mpr (by exact_mod_cast hcoord.symm)
      · intro hd₁ne
        apply hd₁ne
        have hcoord := congrFun hab 1
        change (a 1 : ℝ) = (b 1 : ℝ) at hcoord
        exact sub_eq_zero.mpr (by exact_mod_cast hcoord.symm)
    rcases honly q hqHull with hqa | hqb | hqc
    · have hqaReal : (Int.cast ∘ q : (Fin 2 → ℝ)) = Int.cast ∘ a := by simpa [hqa]
      rw [hqaReal] at hqOpen
      exact habReal (left_mem_openSegment_iff.mp hqOpen)
    · have hqbReal : (Int.cast ∘ q : (Fin 2 → ℝ)) = Int.cast ∘ b := by simpa [hqb]
      rw [hqbReal] at hqOpen
      exact habReal (right_mem_openSegment_iff.mp hqOpen)
    · have hqcReal : (Int.cast ∘ q : (Fin 2 → ℝ)) = Int.cast ∘ c := by simpa [hqc]
      rw [hqcReal, openSegment_eq_image_lineMap] at hqOpen
      rcases hqOpen with ⟨t, _, htEq⟩
      have ht₀ := congrFun htEq 0
      have ht₁ := congrFun htEq 1
      have hDreal : (D : ℝ) = 0 := by
        simp [AffineMap.lineMap_apply_module] at ht₀ ht₁
        have hc₀ : (c 0 : ℝ) - (a 0 : ℝ) =
            t * ((b 0 : ℝ) - (a 0 : ℝ)) := by
          linarith
        have hc₁ : (c 1 : ℝ) - (a 1 : ℝ) =
            t * ((b 1 : ℝ) - (a 1 : ℝ)) := by
          linarith
        simp only [D, d₀, d₁]
        push_cast
        rw [hc₀, hc₁]
        ring
      have hDzero : D = 0 := by exact_mod_cast hDreal
      exact (ne_of_gt hdetPos) (by simpa [D, d₀, d₁] using hDzero)
  let r : ℤ := Int.gcdA d₀ d₁
  let s : ℤ := Int.gcdB d₀ d₁
  let C : ℤ := r * (c 0 - a 0) + s * (c 1 - a 1)
  have hrs : d₀ * r + d₁ * s = 1 := by
    simpa [g, r, s, hgEqOne] using (Int.gcd_eq_gcd_ab d₀ d₁).symm
  let Slin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    Matrix.toLin' !![(d₀ : ℝ), -(s : ℝ); (d₁ : ℝ), (r : ℝ)]
  let S : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
    Slin.toAffineMap +ᵥ AffineMap.const ℝ (Fin 2 → ℝ) (Int.cast ∘ a : (Fin 2 → ℝ))
  have hS_apply_zero (x : (Fin 2 → ℝ)) :
      S x 0 = (d₀ : ℝ) * x 0 - (s : ℝ) * x 1 + (a 0 : ℝ) := by
    simp [S, Slin, Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail]
    ring
  have hS_apply_one (x : (Fin 2 → ℝ)) :
      S x 1 = (d₁ : ℝ) * x 0 + (r : ℝ) * x 1 + (a 1 : ℝ) := by
    simp [S, Slin, Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail]
  have hrsReal : (d₀ : ℝ) * (r : ℝ) + (d₁ : ℝ) * (s : ℝ) = 1 := by
    exact_mod_cast hrs
  have hthirdZero : d₀ * C - s * D + a 0 = c 0 := by
    simp only [C, D]
    linear_combination (c 0 - a 0) * hrs
  have hthirdOne : d₁ * C + r * D + a 1 = c 1 := by
    simp only [C, D]
    linear_combination (c 1 - a 1) * hrs
  have hSinj : Function.Injective S := by
    intro x y hxy
    have hxy₀ := congrFun hxy 0
    have hxy₁ := congrFun hxy 1
    rw [hS_apply_zero x, hS_apply_zero y] at hxy₀
    rw [hS_apply_one x, hS_apply_one y] at hxy₁
    funext k
    fin_cases k
    · change x 0 = y 0
      linear_combination
        (r : ℝ) * hxy₀ + (s : ℝ) * hxy₁ + (y 0 - x 0) * hrsReal
    · change x 1 = y 1
      linear_combination
        -(d₁ : ℝ) * hxy₀ + (d₀ : ℝ) * hxy₁ + (y 1 - x 1) * hrsReal
  let normalized : Fin 3 → (Fin 2 → ℝ) := ![
    (fun _ : Fin 2 ↦ (0 : ℝ)), ![(1 : ℝ), 0], ![(C : ℝ), (D : ℝ)]]
  let original : Fin 3 → (Fin 2 → ℝ) := ![
    (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ))]
  have hSvertices : S ∘ normalized = original := by
    funext i
    fin_cases i
    · funext k
      fin_cases k
      · simp [hS_apply_zero, normalized, original]
      · simp [hS_apply_one, normalized, original]
    · funext k
      fin_cases k
      · simp [hS_apply_zero, normalized, original, d₀]
      · simp [hS_apply_one, normalized, original, d₁]
    · funext k
      fin_cases k
      · change S (![(C : ℝ), (D : ℝ)] : (Fin 2 → ℝ)) 0 = (c 0 : ℝ)
        rw [hS_apply_zero]
        simpa using congrArg (fun n : ℤ ↦ (n : ℝ)) hthirdZero
      · change S (![(C : ℝ), (D : ℝ)] : (Fin 2 → ℝ)) 1 = (c 1 : ℝ)
        rw [hS_apply_one]
        simpa using congrArg (fun n : ℤ ↦ (n : ℝ)) hthirdOne
  have honlyNormalized : ∀ p : Fin 2 → ℤ,
      (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ convexHull ℝ (Set.range normalized) →
        p = (fun _ : Fin 2 ↦ 0) ∨ p = ![(1 : ℤ), 0] ∨ p = ![C, D] := by
    intro p hp
    let q : Fin 2 → ℤ := ![
      a 0 + d₀ * p 0 - s * p 1,
      a 1 + d₁ * p 0 + r * p 1]
    have hqCast : (Int.cast ∘ q : (Fin 2 → ℝ)) = S (Int.cast ∘ p : (Fin 2 → ℝ)) := by
      funext k
      fin_cases k
      · simp [q, hS_apply_zero]
        ring
      · simp [q, hS_apply_one]
        ring
    have hSp : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ convexHull ℝ (Set.range original) := by
      have himage : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ S '' convexHull ℝ (Set.range normalized) :=
        ⟨Int.cast ∘ p, hp, rfl⟩
      rw [S.image_convexHull] at himage
      have hrange : S '' Set.range normalized = Set.range original := by
        rw [← Set.range_comp, hSvertices]
      rwa [hrange] at himage
    have hqHull : (Int.cast ∘ q : (Fin 2 → ℝ)) ∈ convexHull ℝ (Set.range original) := by
      rw [hqCast]
      exact hSp
    have hSzero : S (fun _ : Fin 2 ↦ (0 : ℝ)) = original 0 := by
      have hvalue := congrFun hSvertices 0
      simpa [normalized] using hvalue
    have hSone : S (![(1 : ℝ), 0] : (Fin 2 → ℝ)) = original 1 := by
      have hvalue := congrFun hSvertices 1
      simpa [normalized] using hvalue
    have hSC : S (![(C : ℝ), (D : ℝ)] : (Fin 2 → ℝ)) = original 2 := by
      have hvalue := congrFun hSvertices 2
      simpa [normalized] using hvalue
    rcases honly q (by simpa [original] using hqHull) with hqa | hqb | hqc
    · left
      have hpReal : (Int.cast ∘ p : (Fin 2 → ℝ)) = fun _ : Fin 2 ↦ (0 : ℝ) := by
        apply hSinj
        rw [← hqCast, hqa]
        simpa [original] using hSzero.symm
      funext k
      have hk := congrFun hpReal k
      change (p k : ℝ) = 0 at hk
      exact_mod_cast hk
    · right
      left
      have hpReal : (Int.cast ∘ p : (Fin 2 → ℝ)) = ![(1 : ℝ), 0] := by
        apply hSinj
        rw [← hqCast, hqb]
        simpa [original] using hSone.symm
      funext k
      fin_cases k
      · have hk := congrFun hpReal 0
        change (p 0 : ℝ) = 1 at hk
        change p 0 = 1
        exact_mod_cast hk
      · have hk := congrFun hpReal 1
        change (p 1 : ℝ) = 0 at hk
        change p 1 = 0
        exact_mod_cast hk
    · right
      right
      have hpReal : (Int.cast ∘ p : (Fin 2 → ℝ)) = ![(C : ℝ), (D : ℝ)] := by
        apply hSinj
        rw [← hqCast, hqc]
        simpa [original] using hSC.symm
      funext k
      fin_cases k
      · have hk := congrFun hpReal 0
        change (p 0 : ℝ) = (C : ℝ) at hk
        change p 0 = C
        exact_mod_cast hk
      · have hk := congrFun hpReal 1
        change (p 1 : ℝ) = (D : ℝ) at hk
        change p 1 = D
        exact_mod_cast hk
  have hD : D = 1 := by
    apply LatticeTriangle.normalized_height_eq_one C D
    · simpa [D, d₀, d₁] using hdetPos
    · simpa [normalized] using honlyNormalized
  simpa [D, d₀, d₁] using hD

/-- A lattice triangle with nonzero determinant whose closed hull contains no other lattice point
has absolute determinant one. -/
lemma LatticeTriangle.abs_det_eq_one
    (a b c : Fin 2 → ℤ)
    (hdet : PlanarTriangle.det (Int.cast ∘ a) (Int.cast ∘ b) (Int.cast ∘ c) ≠ 0)
    (honly : ∀ p : Fin 2 → ℤ,
      (Int.cast ∘ p : (Fin 2 → ℝ)) ∈
          convexHull ℝ (Set.range ![
            (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ))]) →
        p = a ∨ p = b ∨ p = c) :
    |PlanarTriangle.det (Int.cast ∘ a) (Int.cast ∘ b) (Int.cast ∘ c)| = 1 := by
  let D : ℤ :=
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  have hDreal :
      (D : ℝ) = PlanarTriangle.det (Int.cast ∘ a) (Int.cast ∘ b) (Int.cast ∘ c) := by
    simp only [D, PlanarTriangle.det, Function.comp_apply]
    push_cast
    ring
  have hDne : D ≠ 0 := by
    intro hDzero
    apply hdet
    rw [← hDreal, hDzero]
    norm_num
  rcases lt_or_gt_of_ne hDne with hDneg | hDpos
  · have hswapPos :
        0 < (c 0 - a 0) * (b 1 - a 1) - (c 1 - a 1) * (b 0 - a 0) := by
      simp only [D] at hDneg
      nlinarith
    have honlySwap : ∀ p : Fin 2 → ℤ,
        (Int.cast ∘ p : (Fin 2 → ℝ)) ∈
            convexHull ℝ (Set.range ![
              (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ))]) →
          p = a ∨ p = c ∨ p = b := by
      intro p hp
      have hpOriginal :
          (Int.cast ∘ p : (Fin 2 → ℝ)) ∈
            convexHull ℝ (Set.range ![
              (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ))]) := by
        apply convexHull_mono (s := Set.range ![
          (Int.cast ∘ a : (Fin 2 → ℝ)), (Int.cast ∘ c : (Fin 2 → ℝ)), (Int.cast ∘ b : (Fin 2 → ℝ))])
        · rintro x ⟨i, rfl⟩
          fin_cases i
          · exact Set.mem_range_self 0
          · exact Set.mem_range_self 2
          · exact Set.mem_range_self 1
        · exact hp
      rcases honly p hpOriginal with hpa | hpb | hpc
      · exact Or.inl hpa
      · exact Or.inr (Or.inr hpb)
      · exact Or.inr (Or.inl hpc)
    have hswapOne :=
      LatticeTriangle.intDet_eq_one_of_pos a c b hswapPos honlySwap
    have hD : D = -1 := by
      simp only [D] at hswapOne ⊢
      nlinarith
    rw [← hDreal, hD]
    norm_num
  · have hDone : D = 1 := by
      apply LatticeTriangle.intDet_eq_one_of_pos a b c
      · simpa [D] using hDpos
      · exact honly
    rw [← hDreal, hDone]
    norm_num
