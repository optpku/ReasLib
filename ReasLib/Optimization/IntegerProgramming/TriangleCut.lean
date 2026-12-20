/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Data.Fin.VecNotation
public import ReasLib.Analysis.Convex.SublinearGauge
public import ReasLib.Optimization.IntegerProgramming.LatticeFree
public import ReasLib.Optimization.MaxLinearRepresentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FinCases

/-!
# Intersection cuts from a lattice-free triangle

Translate the triangle with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)` so that
the interior point `(1 / 2, 1 / 2)` becomes the origin. The gauge of the
translated triangle is the maximum of three normalized facet forms, each
linear on its cone of maximizing directions.

Lattice-freeness gives a valid intersection cut for nonnegative ray weights
whose tableau point has integer coordinates. Evaluating the gauge on four
specified rays gives the cut coefficients `1`, `3 / 2`, `1 / 2`, and `3 / 2`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.4.
-/

public section

open scoped BigOperators Matrix Pointwise

namespace ReasLib.Optimization.IntegerProgramming.TriangleCut

/-- The right triangle with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)`. -/
@[expose] def triangle : Set (Fin 2 → ℝ) :=
  {x : (Fin 2 → ℝ) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)}

/-- The right triangle consists of points with nonnegative coordinates summing to at most two. -/
lemma triangle_eq_nonneg_sum_le :
    triangle =
      {x : (Fin 2 → ℝ) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} := by
  rfl

/-- The triangle is given by the three normalized facet inequalities in coordinates
relative to `(1/2, 1/2)`. -/
theorem triangle_eq_normalized_facets :
    triangle =
      {x : (Fin 2 → ℝ) |
        (-2 : ℝ) * (x 0 - (1 / 2 : ℝ)) ≤ 1 ∧
        (-2 : ℝ) * (x 1 - (1 / 2 : ℝ)) ≤ 1 ∧
        (x 0 - (1 / 2 : ℝ)) + (x 1 - (1 / 2 : ℝ)) ≤ 1} := by
  -- Rewrite the triangle into its standard nonnegative-coordinate description first.
  rw [triangle_eq_nonneg_sum_le]
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hxsum⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro hx
    rcases hx with ⟨hx0, hx1, hxsum⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The point `(1/2, 1/2)` used as the apex of cuts from the right triangle. -/
@[expose] noncomputable def apex : (Fin 2 → ℝ) :=
  ![(1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- The apex has coordinates `(1/2, 1/2)`. -/
theorem apex_eq :
    apex = ![(1 / 2 : ℝ), (1 / 2 : ℝ)] :=
  rfl

/-- The translated triangle `K = B - bbar`, where `bbar = (1/2, 1/2)` is the apex. -/
@[expose] def shiftedTriangle : Set (Fin 2 → ℝ) :=
  {rho : (Fin 2 → ℝ) | rho + apex ∈ triangle}

/-- The translated triangle is defined by the closed facet bounds
`-2 ρ₁ ≤ 1`, `-2 ρ₂ ≤ 1`, and `ρ₁ + ρ₂ ≤ 1`. -/
theorem shiftedTriangle_eq_facets :
    shiftedTriangle =
      {rho : (Fin 2 → ℝ) |
        (-2 : ℝ) * rho 0 ≤ 1 ∧
        (-2 : ℝ) * rho 1 ≤ 1 ∧
        rho 0 + rho 1 ≤ 1} := by
  ext rho
  constructor
  · intro hrho
    -- Translating by the apex converts the shifted set back to the original triangle inequalities.
    change rho + apex ∈ triangle at hrho
    rw [triangle_eq_normalized_facets, apex_eq] at hrho
    simpa [Matrix.vecHead, Matrix.vecTail] using hrho
  · intro hrho
    -- The same arithmetic reverses the translation.
    change rho + apex ∈ triangle
    rw [triangle_eq_normalized_facets, apex_eq]
    simpa [Matrix.vecHead, Matrix.vecTail] using hrho

/-- A point lies in the interior of the right triangle exactly when all three
triangle inequalities are strict. -/
lemma mem_interior_triangle_iff
    (x : (Fin 2 → ℝ)) :
    x ∈ interior triangle ↔
      0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < (2 : ℝ) := by
  rw [triangle_eq_nonneg_sum_le]
  constructor
  · intro hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hεpos, hεsubset⟩
    let y0 : (Fin 2 → ℝ) := ![x 0 - ε / 2, x 1]
    let y1 : (Fin 2 → ℝ) := ![x 0, x 1 - ε / 2]
    let ys : (Fin 2 → ℝ) := ![x 0 + ε / 4, x 1 + ε / 4]
    have hy0_ball : y0 ∈ Metric.ball x ε := by
      -- A small negative perturbation in the first coordinate stays in the ball.
      have hhalf : ε / 2 < ε := by linarith
      have hεabs : |ε| = ε := abs_of_pos hεpos
      rw [Metric.mem_ball, dist_pi_lt_iff]
      · intro i
        fin_cases i
        · calc
            dist (y0 0) (x 0) = ε / 2 := by
              have hneg : -ε / 2 < 0 := by linarith
              have hneg' : -(ε / 2 : ℝ) < 0 := by linarith
              dsimp [y0]
              rw [Real.dist_eq]
              calc
                |x 0 - ε / 2 - x 0| = |-(ε / 2 : ℝ)| := by ring_nf
                _ = -(-(ε / 2 : ℝ)) := abs_of_neg hneg'
                _ = ε / 2 := by ring
            _ < ε := hhalf
        · simpa [y0, Real.dist_eq] using hεpos
      · exact hεpos
    have hy1_ball : y1 ∈ Metric.ball x ε := by
      -- A small negative perturbation in the second coordinate stays in the ball.
      have hhalf : ε / 2 < ε := by linarith
      have hεabs : |ε| = ε := abs_of_pos hεpos
      rw [Metric.mem_ball, dist_pi_lt_iff]
      · intro i
        fin_cases i
        · simpa [y1, Real.dist_eq] using hεpos
        · calc
            dist (y1 1) (x 1) = ε / 2 := by
              have hneg : -ε / 2 < 0 := by linarith
              have hneg' : -(ε / 2 : ℝ) < 0 := by linarith
              dsimp [y1]
              rw [Real.dist_eq]
              calc
                |x 1 - ε / 2 - x 1| = |-(ε / 2 : ℝ)| := by ring_nf
                _ = -(-(ε / 2 : ℝ)) := abs_of_neg hneg'
                _ = ε / 2 := by ring
            _ < ε := hhalf
      · exact hεpos
    have hys_ball : ys ∈ Metric.ball x ε := by
      -- A small positive perturbation of both coordinates still stays inside the ball.
      have hquarter : ε / 4 < ε := by linarith
      have hεabs : |ε| = ε := abs_of_pos hεpos
      rw [Metric.mem_ball, dist_pi_lt_iff]
      · intro i
        fin_cases i <;> simpa [ys, Real.dist_eq, hεabs] using hquarter
      · exact hεpos
    have hy0_mem : y0 ∈ {x : (Fin 2 → ℝ) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} :=
      hεsubset hy0_ball
    have hy1_mem : y1 ∈ {x : (Fin 2 → ℝ) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} :=
      hεsubset hy1_ball
    have hys_mem : ys ∈ {x : (Fin 2 → ℝ) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (2 : ℝ)} :=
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
      -- The radius is bounded by the three positive margins from the strict inequalities.
      refine lt_min ?_ ?_
      · linarith
      · refine lt_min ?_ ?_ <;> linarith
    refine mem_interior_iff_mem_nhds.2 <| Metric.mem_nhds_iff.2 ⟨ε, hεpos, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff] at hy
    · have hy0_abs : |y 0 - x 0| < ε := by simpa [Real.dist_eq] using hy 0
      have hy1_abs : |y 1 - x 1| < ε := by simpa [Real.dist_eq] using hy 1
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
      refine ⟨?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
    · exact hεpos

/-- The interior of the right triangle contains no integer lattice point. -/
theorem is_lattice_free_triangle :
    is_lattice_free triangle := by
  rw [is_lattice_free_iff]
  intro z hz
  rcases (mem_interior_triangle_iff (Int.cast ∘ z)).1 hz with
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

/-- The point `bbar = (1/2, 1/2)` lies in the interior of the right triangle. -/
theorem apex_mem_interior :
    apex ∈ interior triangle := by
  -- All three strict triangle inequalities hold at the midpoint `(1/2, 1/2)`.
  rw [apex_eq]
  have hstrict :
      0 < (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : (Fin 2 → ℝ)) 0 ∧
        0 < (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : (Fin 2 → ℝ)) 1 ∧
        (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : (Fin 2 → ℝ)) 0 + (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : (Fin 2 → ℝ)) 1 <
          (2 : ℝ) := by
    norm_num
  exact (mem_interior_triangle_iff ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).2 hstrict

/-- The maximum of the three normalized linear facet functionals on a displacement. -/
@[expose] def facetMax (rho : (Fin 2 → ℝ)) : ℝ :=
  max (max ((-2 : ℝ) * rho 0) ((-2 : ℝ) * rho 1)) (rho 0 + rho 1)

/-- The maximum of the three facet functionals is nonnegative at every displacement. -/
lemma facetMax_nonneg
    (rho : (Fin 2 → ℝ)) :
    0 ≤ facetMax rho := by
  -- If all three branches were negative, the first two would force positive coordinates, which
  -- contradicts negativity of their sum.
  by_contra hneg
  have hmax : facetMax rho < 0 := lt_of_not_ge hneg
  have h0 : (-2 : ℝ) * rho 0 < 0 := by
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have h1 : (-2 : ℝ) * rho 1 < 0 := by
    exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have hsum : rho 0 + rho 1 < 0 := by
    exact lt_of_le_of_lt (le_max_right _ _) hmax
  linarith

/-- The facet maximum is subadditive on displacements in the plane. -/
lemma facetMax_add_le
    (rho sigma : (Fin 2 → ℝ)) :
    facetMax (rho + sigma) ≤ facetMax rho + facetMax sigma := by
  have hρ0 : (-2 : ℝ) * rho 0 ≤ facetMax rho := by
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hρ1 : (-2 : ℝ) * rho 1 ≤ facetMax rho := by
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hρs : rho 0 + rho 1 ≤ facetMax rho := by
    exact le_max_right _ _
  have hσ0 : (-2 : ℝ) * sigma 0 ≤ facetMax sigma := by
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hσ1 : (-2 : ℝ) * sigma 1 ≤ facetMax sigma := by
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hσs : sigma 0 + sigma 1 ≤ facetMax sigma := by
    exact le_max_right _ _
  -- Each branch of the maximum is bounded separately by the sum of the two branch maxima.
  unfold facetMax
  refine max_le ?_ ?_
  · refine max_le ?_ ?_
    · calc
        (-2 : ℝ) * (rho + sigma) 0
            = (-2 : ℝ) * (rho 0 + sigma 0) := by
              rfl
        _ = (-2 : ℝ) * rho 0 + (-2 : ℝ) * sigma 0 := by
              ring
        _ ≤ facetMax rho + facetMax sigma :=
          add_le_add hρ0 hσ0
    · calc
        (-2 : ℝ) * (rho + sigma) 1
            = (-2 : ℝ) * (rho 1 + sigma 1) := by
              rfl
        _ = (-2 : ℝ) * rho 1 + (-2 : ℝ) * sigma 1 := by
              ring
        _ ≤ facetMax rho + facetMax sigma :=
          add_le_add hρ1 hσ1
  · calc
      (rho + sigma) 0 + (rho + sigma) 1
          = (rho 0 + sigma 0) + (rho 1 + sigma 1) := by
              rfl
      _ = (rho 0 + rho 1) + (sigma 0 + sigma 1) := by
              ring
      _ ≤ facetMax rho + facetMax sigma :=
        add_le_add hρs hσs

/-- The facet maximum is homogeneous for nonnegative real scalars. -/
lemma facetMax_smul_nonneg
    (rho : (Fin 2 → ℝ))
    {c : ℝ}
    (hc : 0 ≤ c) :
    facetMax (c • rho) = c * facetMax rho := by
  have h0 : (-2 : ℝ) * (c • rho) 0 = c * ((-2 : ℝ) * rho 0) := by
    simp [Pi.smul_apply, mul_left_comm]
  have h1 : (-2 : ℝ) * (c • rho) 1 = c * ((-2 : ℝ) * rho 1) := by
    simp [Pi.smul_apply, mul_left_comm]
  have hsum : (c • rho) 0 + (c • rho) 1 = c * (rho 0 + rho 1) := by
    simp [Pi.smul_apply, mul_add]
  -- Pull the nonnegative scalar out of the nested maxima one layer at a time.
  rw [facetMax, h0, h1, hsum, ← mul_max_of_nonneg _ _ hc,
    ← mul_max_of_nonneg _ _ hc]
  simp [facetMax]

private theorem facetMax_sublinear : facetMax.Sublinear :=
  ⟨facetMax_add_le, fun r _ hc ↦ facetMax_smul_nonneg r hc.le⟩

/-- The translated triangle `K = B - bbar` is the unit sublevel set of the facet maximum. -/
lemma shiftedTriangle_eq_unit_sublevel :
    shiftedTriangle = {rho : (Fin 2 → ℝ) | facetMax rho ≤ 1} := by
  -- Expanding the nested maximum turns the unit sublevel condition into the three facet
  -- inequalities defining the shifted triangle.
  rw [shiftedTriangle_eq_facets]
  ext rho
  constructor <;> intro h <;> simpa [facetMax, max_le_iff, and_assoc] using h

private theorem convex_shiftedTriangle : Convex ℝ shiftedTriangle := by
  rw [shiftedTriangle_eq_unit_sublevel]
  exact convex_sublinear_unit_sublevel_set facetMax_sublinear

/-- Dilation of the translated triangle by `a > 0` changes the three facet bounds from one to `a`. -/
lemma mem_smul_shiftedTriangle_iff
    {a : ℝ}
    (ha : 0 < a)
    (rho : (Fin 2 → ℝ)) :
    rho ∈ a • shiftedTriangle ↔
      (-2 : ℝ) * rho 0 ≤ a ∧
      (-2 : ℝ) * rho 1 ≤ a ∧
      rho 0 + rho 1 ≤ a := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', shiftedTriangle_eq_facets]
  constructor
  · intro h
    have h' :
        (-2 : ℝ) * (a⁻¹ * rho 0) ≤ 1 ∧
          (-2 : ℝ) * (a⁻¹ * rho 1) ≤ 1 ∧
          a⁻¹ * rho 0 + a⁻¹ * rho 1 ≤ 1 := by
      simpa [
        Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm,
        add_comm, add_left_comm, add_assoc
      ] using h
    rcases h' with ⟨h0, h1, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left h0 ha.le
      simpa [ha.ne', mul_assoc, mul_left_comm, mul_comm] using hmul
    · have hmul := mul_le_mul_of_nonneg_left h1 ha.le
      simpa [ha.ne', mul_assoc, mul_left_comm, mul_comm] using hmul
    · have hmul := mul_le_mul_of_nonneg_left hsum ha.le
      simpa [ha.ne', mul_assoc, mul_left_comm, mul_comm, mul_add] using hmul
  · intro h
    rcases h with ⟨h0, h1, hsum⟩
    have h0' := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 ha.le)
    have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ha.le)
    have hsum' := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 ha.le)
    have h'' :
        (-2 : ℝ) * (a⁻¹ * rho 0) ≤ 1 ∧
          (-2 : ℝ) * (a⁻¹ * rho 1) ≤ 1 ∧
          a⁻¹ * rho 0 + a⁻¹ * rho 1 ≤ 1 := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [ha.ne', mul_assoc, mul_left_comm, mul_comm] using h0'
      · simpa [ha.ne', mul_assoc, mul_left_comm, mul_comm] using h1'
      · simpa [ha.ne', mul_assoc, mul_left_comm, mul_comm, mul_add] using hsum'
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm,
      add_assoc] using h''

/-- The origin lies in the interior of the translated triangle `K = B - bbar`. -/
lemma zero_mem_interior_shiftedTriangle :
    (0 : (Fin 2 → ℝ)) ∈ interior shiftedTriangle := by
  rw [shiftedTriangle_eq_unit_sublevel]
  exact zero_mem_interior_sublinear_unit_sublevel_set facetMax_sublinear

/-- The gauge of `K = B - bbar` at a displacement `ρ` is
`max (max (-2 * ρ₁) (-2 * ρ₂)) (ρ₁ + ρ₂)`. -/
theorem gauge_eq_max
    (rho : (Fin 2 → ℝ)) :
    gauge shiftedTriangle rho =
      max (max ((-2 : ℝ) * rho 0) ((-2 : ℝ) * rho 1)) (rho 0 + rho 1) := by
  rw [shiftedTriangle_eq_unit_sublevel]
  simpa [facetMax, sublinear_unit_sublevel_set] using
    gauge_sublinear_unit_sublevel_set_eq
      (g := facetMax) facetMax_sublinear facetMax_nonneg rho

/-- The three normalized outward facet normals of the translated triangle, in the order
`(-2, 0)`, `(0, -2)`, and `(1, 1)`. -/
@[expose] def facetNormals : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![-2, 0]
  | ⟨1, _⟩ => ![0, -2]
  | _ => ![1, 1]

/-- The first facet normal evaluates at `r` to `-2 * r 0`. -/
@[simp] theorem facetNormals_zero_dot (r : Fin 2 → ℝ) :
    facetNormals 0 ⬝ᵥ r = (-2 : ℝ) * r 0 := by
  have hnormal : facetNormals (0 : Fin 3) = ![-2, 0] := rfl
  rw [hnormal]
  simp [dotProduct, Fin.sum_univ_two]

/-- The second facet normal evaluates at `r` to `-2 * r 1`. -/
@[simp] theorem facetNormals_one_dot (r : Fin 2 → ℝ) :
    facetNormals 1 ⬝ᵥ r = (-2 : ℝ) * r 1 := by
  have hnormal : facetNormals (1 : Fin 3) = ![0, -2] := rfl
  rw [hnormal]
  simp [dotProduct, Fin.sum_univ_two]

/-- The diagonal facet normal evaluates at `r` to `r 0 + r 1`. -/
@[simp] theorem facetNormals_two_dot (r : Fin 2 → ℝ) :
    facetNormals 2 ⬝ᵥ r = r 0 + r 1 := by
  simp [dotProduct, facetNormals]

/-- The gauge of the translated triangle is the maximum of the dot products
of its three normalized facet normals with the displacement `r`. -/
theorem gauge_eq_max_dot (r : Fin 2 → ℝ) :
    gauge shiftedTriangle r =
      max
        (max (facetNormals 0 ⬝ᵥ r)
          (facetNormals 1 ⬝ᵥ r))
        (facetNormals 2 ⬝ᵥ r) := by
  rw [gauge_eq_max,
    facetNormals_zero_dot, facetNormals_one_dot,
    facetNormals_two_dot]

/-- The gauge of the translated triangle is the finite supremum of the dot products
of its normalized facet normals with the displacement `r`. -/
theorem gauge_eq_sup_dot (r : Fin 2 → ℝ) :
    gauge shiftedTriangle r =
      Finset.univ.sup' (by simp : (Finset.univ : Finset (Fin 3)).Nonempty)
        (fun i ↦ facetNormals i ⬝ᵥ r) := by
  rw [gauge_eq_max_dot]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · refine max_le ?_ ?_
      · exact Finset.le_sup' (fun i ↦ facetNormals i ⬝ᵥ r) (by simp)
      · exact Finset.le_sup' (fun i ↦ facetNormals i ⬝ᵥ r) (by simp)
    · exact Finset.le_sup' (fun i ↦ facetNormals i ⬝ᵥ r) (by simp)
  · refine Finset.sup'_le (by simp) (fun i ↦ facetNormals i ⬝ᵥ r) ?_
    intro i hi
    fin_cases i <;> simp

/-- The three normalized facet normals form a max-linear representation of the gauge of
the translated triangle. -/
theorem facetNormals_isMaxLinearRepresentation :
    IsMaxLinearRepresentation
      (gauge shiftedTriangle)
      facetNormals := by
  exact isMaxLinearRepresentation_iff.mpr gauge_eq_sup_dot

/-- The gauge of the translated triangle admits a max-linear representation using at most
three linear functionals. -/
theorem gauge_hasMaxLinearRepresentationOfSizeLE_three :
    HasMaxLinearRepresentationOfSizeLE 3
      (gauge shiftedTriangle) :=
  HasMaxLinearRepresentationOfSizeLE.of_isMaxLinearRepresentation le_rfl
    facetNormals_isMaxLinearRepresentation

/-- The closed dominance cone on which the first linear piece `-2 * r 0` is at
least as large as the other two pieces. -/
@[expose] def facetCone0 : Set (Fin 2 → ℝ) :=
  {r |
    (facetNormals 1 ⬝ᵥ r) ≤ (facetNormals 0 ⬝ᵥ r) ∧
      (facetNormals 2 ⬝ᵥ r) ≤ (facetNormals 0 ⬝ᵥ r)}

/-- A displacement belongs to the first facet cone exactly when `-2 * r 0` dominates
both `-2 * r 1` and `r 0 + r 1`. -/
theorem mem_facetCone0_iff (r : Fin 2 → ℝ) :
    r ∈ facetCone0 ↔
      (-2 : ℝ) * r 0 ≥ (-2 : ℝ) * r 1 ∧ (-2 : ℝ) * r 0 ≥ r 0 + r 1 := by
  simp only [facetCone0, Set.mem_ofPred_eq, facetNormals_zero_dot,
    facetNormals_one_dot, facetNormals_two_dot]

/-- The closed dominance cone on which the second linear piece `-2 * r 1` is at
least as large as the other two pieces. -/
@[expose] def facetCone1 : Set (Fin 2 → ℝ) :=
  {r |
    (facetNormals 0 ⬝ᵥ r) ≤ (facetNormals 1 ⬝ᵥ r) ∧
      (facetNormals 2 ⬝ᵥ r) ≤ (facetNormals 1 ⬝ᵥ r)}

/-- A displacement belongs to the second facet cone exactly when `-2 * r 1` dominates
both `-2 * r 0` and `r 0 + r 1`. -/
theorem mem_facetCone1_iff (r : Fin 2 → ℝ) :
    r ∈ facetCone1 ↔
      (-2 : ℝ) * r 1 ≥ (-2 : ℝ) * r 0 ∧ (-2 : ℝ) * r 1 ≥ r 0 + r 1 := by
  simp only [facetCone1, Set.mem_ofPred_eq, facetNormals_zero_dot,
    facetNormals_one_dot, facetNormals_two_dot]

/-- The closed dominance cone on which the diagonal linear piece `r 0 + r 1` is at
least as large as the other two pieces. -/
@[expose] def facetCone2 : Set (Fin 2 → ℝ) :=
  {r |
    (facetNormals 0 ⬝ᵥ r) ≤ (facetNormals 2 ⬝ᵥ r) ∧
      (facetNormals 1 ⬝ᵥ r) ≤ (facetNormals 2 ⬝ᵥ r)}

/-- A displacement belongs to the diagonal facet cone exactly when `r 0 + r 1` dominates
both `-2 * r 0` and `-2 * r 1`. -/
theorem mem_facetCone2_iff (r : Fin 2 → ℝ) :
    r ∈ facetCone2 ↔
      r 0 + r 1 ≥ (-2 : ℝ) * r 0 ∧ r 0 + r 1 ≥ (-2 : ℝ) * r 1 := by
  simp only [facetCone2, Set.mem_ofPred_eq, facetNormals_zero_dot,
    facetNormals_one_dot, facetNormals_two_dot]

/-- Every displacement in the real plane belongs to at least one of the three facet cones. -/
theorem mem_facetCone0_or_facetCone1_or_facetCone2 (r : Fin 2 → ℝ) :
    r ∈ facetCone0 ∨ r ∈ facetCone1 ∨ r ∈ facetCone2 := by
  -- Compare the first two branches, then place the third branch against the current maximum.
  rcases le_total (facetNormals 1 ⬝ᵥ r) (facetNormals 0 ⬝ᵥ r) with h10 | h01
  · rcases le_total (facetNormals 2 ⬝ᵥ r) (facetNormals 0 ⬝ᵥ r) with h20 | h02
    · left
      exact ⟨h10, h20⟩
    · right
      right
      -- Here branch `2` dominates both others, so `r` lies in `facetCone2`.
      exact ⟨h02, le_trans h10 h02⟩
  · rcases le_total (facetNormals 2 ⬝ᵥ r) (facetNormals 1 ⬝ᵥ r) with h21 | h12
    · right
      left
      exact ⟨h01, h21⟩
    · right
      right
      -- Here branch `2` again dominates both earlier branches.
      exact ⟨le_trans h01 h12, h12⟩

/-- The gauge of the translated triangle equals `-2 * r 0` on the first facet cone. -/
theorem gauge_eq_on_facetCone0
    (r : Fin 2 → ℝ)
    (hr : r ∈ facetCone0) :
    gauge shiftedTriangle r = (-2 : ℝ) * r 0 := by
  rcases hr with ⟨h10, h20⟩
  -- Rewrite the gauge as a maximum of the three branches and collapse to branch `0`.
  rw [gauge_eq_max_dot]
  rw [max_eq_left h10, max_eq_left h20]
  exact facetNormals_zero_dot r

/-- The gauge of the translated triangle equals `-2 * r 1` on the second facet cone. -/
theorem gauge_eq_on_facetCone1
    (r : Fin 2 → ℝ)
    (hr : r ∈ facetCone1) :
    gauge shiftedTriangle r = (-2 : ℝ) * r 1 := by
  rcases hr with ⟨h01, h21⟩
  -- Rewrite the gauge as a maximum of the three branches and collapse to branch `1`.
  rw [gauge_eq_max_dot]
  rw [max_eq_right h01, max_eq_left h21]
  exact facetNormals_one_dot r

/-- The gauge of the translated triangle equals `r 0 + r 1` on the diagonal facet cone. -/
theorem gauge_eq_on_facetCone2
    (r : Fin 2 → ℝ)
    (hr : r ∈ facetCone2) :
    gauge shiftedTriangle r = r 0 + r 1 := by
  rcases hr with ⟨h02, h12⟩
  -- Rewrite the gauge as a maximum of the three branches and collapse to branch `2`.
  rw [gauge_eq_max_dot]
  rw [max_eq_right (max_le h02 h12)]
  exact facetNormals_two_dot r

/-- A displacement lies in the interior of the translated triangle exactly when
all three normalized facet bounds are strict. -/
lemma mem_interior_shiftedTriangle_iff
    (rho : (Fin 2 → ℝ)) :
    rho ∈ interior shiftedTriangle ↔
      (-2 : ℝ) * rho 0 < 1 ∧
      (-2 : ℝ) * rho 1 < 1 ∧
      rho 0 + rho 1 < 1 := by
  -- Interior membership is equivalent to strict gauge inequality, then to strict branch bounds.
  calc
    rho ∈ interior shiftedTriangle ↔
        gauge shiftedTriangle rho < 1 := by
          exact
            (gauge_lt_one_iff_mem_interior convex_shiftedTriangle
              (mem_interior_iff_mem_nhds.mp zero_mem_interior_shiftedTriangle)).symm
    _ ↔ facetMax rho < 1 := by
      rw [gauge_eq_max]
      simp [facetMax]
    _ ↔ (-2 : ℝ) * rho 0 < 1 ∧ (-2 : ℝ) * rho 1 < 1 ∧ rho 0 + rho 1 < 1 := by
      simp [facetMax, and_assoc]

/-- An integer vector embedded in the real plane lies outside the interior of the triangle. -/
lemma intCast_not_mem_interior
    (z : Fin 2 → ℤ) :
    (Int.cast ∘ z : (Fin 2 → ℝ)) ∉ interior triangle := by
  -- Lattice-freeness exactly excludes embedded integer points from the interior.
  exact (is_lattice_free_iff.mp is_lattice_free_triangle) z

/-- If a nonnegative combination of rays from the apex ends at an embedded integer vector,
the weighted sum of their gauges in the translated triangle is at least one. -/
private theorem one_le_sum_gauge {k : ℕ}
    (rays : Fin k → Fin 2 → ℝ) (weights : Fin k → ℝ) (z : Fin 2 → ℤ)
    (hweights : ∀ j, 0 ≤ weights j)
    (hz : apex + ∑ j, weights j • rays j = (Int.cast ∘ z : Fin 2 → ℝ)) :
    1 ≤ ∑ j, weights j * gauge shiftedTriangle (rays j) := by
  let ρ : Fin 2 → ℝ := ∑ j, weights j • rays j
  have hρ : apex + ρ = (Int.cast ∘ z : Fin 2 → ℝ) := hz
  have hρ0 : (z 0 : ℝ) = (1 / 2 : ℝ) + ρ 0 := by
    simpa [apex_eq, Function.comp_def] using (congrFun hρ 0).symm
  have hρ1 : (z 1 : ℝ) = (1 / 2 : ℝ) + ρ 1 := by
    simpa [apex_eq, Function.comp_def] using (congrFun hρ 1).symm
  have hnot : ρ ∉ interior shiftedTriangle := by
    intro hmem
    rcases (mem_interior_shiftedTriangle_iff ρ).1 hmem with ⟨h0, h1, hsum⟩
    apply intCast_not_mem_interior z
    apply (mem_interior_triangle_iff _).2
    change 0 < (z 0 : ℝ) ∧ 0 < (z 1 : ℝ) ∧ (z 0 : ℝ) + (z 1 : ℝ) < 2
    rw [hρ0, hρ1]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hzero := mem_interior_iff_mem_nhds.mp zero_mem_interior_shiftedTriangle
  have hlower : 1 ≤ gauge shiftedTriangle ρ :=
    le_of_not_gt fun hlt ↦ hnot ((gauge_lt_one_iff_mem_interior convex_shiftedTriangle hzero).1 hlt)
  calc
    1 ≤ gauge shiftedTriangle ρ := hlower
    _ ≤ ∑ j, gauge shiftedTriangle (weights j • rays j) :=
      gauge_sum_le convex_shiftedTriangle (absorbent_nhds_zero hzero) Finset.univ _
    _ = ∑ j, weights j * gauge shiftedTriangle (rays j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gauge_smul_of_nonneg (hweights j), smul_eq_mul]

/-- In the two-row tableau with apex `(1/2, 1/2)` and rays `(1/4, 3/4)`,
`(-3/4, -1/4)`, `(-1/4, 3/4)`, and `(1, -3/4)`, integral coordinates `x1` and `x2`
and nonnegative ray weights `x3` through `x6` imply the intersection cut
`x3 + (3/2) x4 + (1/2) x5 + (3/2) x6 ≥ 1`. -/
theorem four_ray_cut_valid
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 :
      x1 = (1 / 2 : ℝ) + (1 / 4 : ℝ) * x3 - (3 / 4 : ℝ) * x4 - (1 / 4 : ℝ) * x5 + x6)
    (hx2 :
      x2 = (1 / 2 : ℝ) + (3 / 4 : ℝ) * x3 - (1 / 4 : ℝ) * x4 + (3 / 4 : ℝ) * x5 -
        (3 / 4 : ℝ) * x6)
    (hx1_int : ∃ z1 : ℤ, x1 = z1)
    (hx2_int : ∃ z2 : ℤ, x2 = z2)
    (hx3_nonneg : 0 ≤ x3)
    (hx4_nonneg : 0 ≤ x4)
    (hx5_nonneg : 0 ≤ x5)
    (hx6_nonneg : 0 ≤ x6) :
    x3 + (3 / 2 : ℝ) * x4 + (1 / 2 : ℝ) * x5 + (3 / 2 : ℝ) * x6 ≥ 1 := by
  rcases hx1_int with ⟨z1, hz1⟩
  rcases hx2_int with ⟨z2, hz2⟩
  let ρ₃ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let ρ₄ : Fin 2 → ℝ := ![-3 / 4, -1 / 4]
  let ρ₅ : Fin 2 → ℝ := ![-1 / 4, 3 / 4]
  let ρ₆ : Fin 2 → ℝ := ![1, -3 / 4]
  let rays : Fin 4 → Fin 2 → ℝ := ![ρ₃, ρ₄, ρ₅, ρ₆]
  let weights : Fin 4 → ℝ := ![x3, x4, x5, x6]
  have hweights (j : Fin 4) : 0 ≤ weights j := by
    fin_cases j
    · exact hx3_nonneg
    · exact hx4_nonneg
    · exact hx5_nonneg
    · exact hx6_nonneg
  have htableau : apex + ∑ j, weights j • rays j =
      (Int.cast ∘ (![z1, z2] : Fin 2 → ℤ) : Fin 2 → ℝ) := by
    rw [apex_eq]
    funext i
    simp only [Pi.add_apply, Finset.sum_apply]
    fin_cases i
    · simp [Fin.sum_univ_succ, weights, rays, ρ₃, ρ₄, ρ₅, ρ₆, Pi.smul_apply, ← hz1]
      linarith
    · simp [Fin.sum_univ_succ, weights, rays, ρ₃, ρ₄, ρ₅, ρ₆, Pi.smul_apply, ← hz2]
      linarith
  have h₃ : gauge shiftedTriangle ρ₃ = 1 := by norm_num [gauge_eq_max, ρ₃]
  have h₄ : gauge shiftedTriangle ρ₄ = 3 / 2 := by norm_num [gauge_eq_max, ρ₄]
  have h₅ : gauge shiftedTriangle ρ₅ = 1 / 2 := by norm_num [gauge_eq_max, ρ₅]
  have h₆ : gauge shiftedTriangle ρ₆ = 3 / 2 := by norm_num [gauge_eq_max, ρ₆]
  have hcut := one_le_sum_gauge rays weights ![z1, z2] hweights htableau
  simp [Fin.sum_univ_succ, weights, rays, h₃, h₄, h₅, h₆] at hcut
  linarith

end ReasLib.Optimization.IntegerProgramming.TriangleCut
