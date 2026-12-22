/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IntegerHull
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import Mathlib.Logic.Function.Iterate

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated split closures of a symmetric quadrilateral

The starting quadrilateral in the nonnegative quadrant has slanted bounds
`x₂ ≤ 1 + x₁ / 4` and `x₁ ≤ 1 + x₂ / 4`. Applying the two-sided split closure
replaces the common denominator `q` by `q² - 2`. The top vertex at each stage
still has a coordinate greater than one, outside the integer hull. No finite
positive iterate reaches that hull.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

open scoped BigOperators IntegerVectorNotation Matrix

public section

noncomputable section

namespace SymmetricSplitQuadrilateral

/-- A point on a segment between two branch points lies in the split
hull. -/
private lemma mem_split_hull_of_segment
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x y z : Fin n → ℝ}
    (hx :
      x ∈ split_branch_lower P π π0 ∪
        split_branch_upper P π π0)
    (hy :
      y ∈ split_branch_lower P π π0 ∪
        split_branch_upper P π π0)
    (hz : z ∈ segment ℝ x y) :
    z ∈ split_hull P π π0 := by
  exact (segment_subset_convexHull hx hy) hz

/-- The strict upper split halfspace
`{x | Int.realDotProduct π x < π₀ + 1}` is convex. -/
private lemma split_dot_strict_upper_halfspace_convex
    {n : ℕ}
    (π : Fin n → ℤ)
    (π0 : ℤ) :
    Convex ℝ {x : Fin n → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
  intro x hx y hy a b ha hb hab
  -- Rewrite the split functional on the affine combination and keep one strict inequality.
  have hsplit :
      Int.realDotProduct π (a • x + b • y) = a * Int.realDotProduct π x + b * Int.realDotProduct π y := by
    rw [Int.realDotProduct_eq_sum, Int.realDotProduct_eq_sum, Int.realDotProduct_eq_sum]
    calc
      ∑ j : Fin n, (π j : ℝ) * (a * x j + b * y j)
          = ∑ j : Fin n, (a * ((π j : ℝ) * x j) + b * ((π j : ℝ) * y j)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = a * ∑ j : Fin n, (π j : ℝ) * x j + b * ∑ j : Fin n, (π j : ℝ) * y j := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  by_cases ha_zero : a = 0
  · have hb_one : b = 1 := by linarith
    simpa [ha_zero, hb_one, hsplit] using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_zero)
    have hx' : a * Int.realDotProduct π x < a * ((π0 : ℝ) + 1) := by
      exact mul_lt_mul_of_pos_left hx ha_pos
    have hy' : b * Int.realDotProduct π y ≤ b * ((π0 : ℝ) + 1) := by
      exact mul_le_mul_of_nonneg_left hy.le hb
    calc
      Int.realDotProduct π (a • x + b • y) = a * Int.realDotProduct π x + b * Int.realDotProduct π y := hsplit
      _ < a * ((π0 : ℝ) + 1) + b * ((π0 : ℝ) + 1) := by
            exact add_lt_add_of_lt_of_le hx' hy'
      _ = (π0 : ℝ) + 1 := by
            calc
              a * ((π0 : ℝ) + 1) + b * ((π0 : ℝ) + 1)
                  = (a + b) * ((π0 : ℝ) + 1) := by ring
              _ = (π0 : ℝ) + 1 := by rw [hab, one_mul]

/-- The four constraint rows for nonnegativity and the two slanted facets of the symmetric
quadrilateral with denominator four. -/
@[expose] def A : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![-1, 0],
    ![0, -1],
    ![-(1 / 4 : ℝ), 1],
    ![1, -(1 / 4 : ℝ)]]

/-- The right-hand side of the matrix system `A *ᵥ x ≤ b`, with zero bounds for nonnegativity
and unit bounds for the slanted facets. -/
@[expose] def b : Fin 4 → ℝ :=
  ![0, 0, 1, 1]

/-- The matrix feasible region
`P = {(x₁, x₂) ∈ ℝ² | x₁ ≥ 0, x₂ ≥ 0, x₂ ≤ 1 + x₁ / 4, x₁ ≤ 1 + x₂ / 4}`. -/
@[expose] def polyhedron : Set (Fin 2 → ℝ) :=
  primal_feasible_region A b

/-- Membership in the quadrilateral is equivalent to nonnegative coordinates and the two slanted
facet inequalities. -/
theorem mem_polyhedron_iff
    {x : Fin 2 → ℝ} :
    x ∈ polyhedron ↔
      0 ≤ x 0 ∧
        0 ≤ x 1 ∧
          x 1 ≤ 1 + (1 / 4 : ℝ) * x 0 ∧
            x 0 ≤ 1 + (1 / 4 : ℝ) * x 1 := by
  rw [polyhedron, mem_primal_feasible_region_iff A b x]
  constructor
  · intro hx
    have h0 : -x 0 ≤ 0 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using hx 0
    have h1 : -x 1 ≤ 0 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using hx 1
    have h2 : -((1 / 4 : ℝ) * x 0) + x 1 ≤ 1 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using hx 2
    have h3 : x 0 - (1 / 4 : ℝ) * x 1 ≤ 1 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using hx 3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hx0, hx1, hx2, hx3⟩ i
    fin_cases i
    · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith

/-- The pure-integer set `S = P ∩ ℤ²` of the symmetric quadrilateral `P`. -/
@[expose] def integerSet : Set (Fin 2 → ℝ) :=
  polyhedron ∩ ℤ^2

/-- A point belongs to `integerSet` exactly when it is feasible in the quadrilateral and belongs
to the embedded integer lattice `ℤ^2`. -/
theorem mem_integerSet_iff
    {x : Fin 2 → ℝ} :
    x ∈ integerSet ↔ x ∈ polyhedron ∧ x ∈ ℤ^2 :=
  Iff.rfl

/-- Membership in `integerSet` is equivalently feasibility in `P` together with
integrality of both coordinates. -/
theorem mem_integerSet_iff_forall
    {x : Fin 2 → ℝ} :
    x ∈ integerSet ↔
      x ∈ polyhedron ∧ ∀ i, ∃ z : ℤ, x i = (z : ℝ) := by
  rw [mem_integerSet_iff, mem_integerVectors_iff_forall]
  simp [Set.mem_range, eq_comm]

/-- The lattice intersection `integerSet` is the set of pure-integer points of the quadrilateral. -/
theorem integerSet_eq_points :
    integerSet = IntegerHull.points polyhedron := by
  rfl

/-- The pure-integer hull of the quadrilateral is the convex hull of its lattice intersection
`S = P ∩ ℤ²`. -/
theorem hull_eq_convexHull_integerSet :
    IntegerHull.hull polyhedron = convexHull ℝ integerSet := by
  simp [IntegerHull.hull, integerSet_eq_points]

/-- The apex `(4 / 3, 4 / 3)` of the quadrilateral. -/
@[expose] def apex : Fin 2 → ℝ :=
  ![(4 / 3 : ℝ), (4 / 3 : ℝ)]

/-- The point `(4 / 3, 4 / 3)` satisfies the four inequalities of the quadrilateral. -/
lemma apex_mem_polyhedron :
    apex ∈ polyhedron := by
  -- Convert to the displayed inequality system and check the coordinates directly.
  refine mem_polyhedron_iff.2 ?_
  norm_num [apex]

/-- Every integer feasible point of `polyhedron` has first
coordinate at most `1`. -/
private lemma integerPoint_first_le_one
    {x : Fin 2 → ℝ}
    (hxP : x ∈ polyhedron)
    (hxInt : x ∈ ℤ^2) :
    x 0 ≤ 1 := by
  -- First unpack the quadrilateral inequalities and the integrality of the two coordinates.
  rw [mem_polyhedron_iff] at hxP
  rw [mem_integerVectors_iff_forall] at hxInt
  obtain ⟨z0, hz0⟩ := hxInt 0
  obtain ⟨z1, hz1⟩ := hxInt 1
  rcases hxP with ⟨hx0_nonneg, hx1_nonneg, hx1_upper, hx0_upper⟩
  -- The two slanted inequalities force the second coordinate below `2`.
  have hx1_lt_two : x 1 < 2 := by
    nlinarith
  have hz1_lt_two : z1 < 2 := by
    rw [← hz1] at hx1_lt_two
    exact_mod_cast hx1_lt_two
  have hz1_le_one : z1 ≤ 1 := by
    have hz1_nonneg : 0 ≤ z1 := by
      have hz1_nonneg_real : (0 : ℝ) ≤ z1 := by
        simpa [hz1] using hx1_nonneg
      exact_mod_cast hz1_nonneg_real
    omega
  have hx1_le_one : x 1 ≤ 1 := by
    rw [← hz1]
    exact_mod_cast hz1_le_one
  -- Then the fourth inequality forces the first coordinate below `2`.
  have hx0_lt_two : x 0 < 2 := by
    nlinarith
  have hz0_lt_two : z0 < 2 := by
    rw [← hz0] at hx0_lt_two
    exact_mod_cast hx0_lt_two
  have hz0_le_one : z0 ≤ 1 := by
    have hz0_nonneg : 0 ≤ z0 := by
      have hz0_nonneg_real : (0 : ℝ) ≤ z0 := by
        simpa [hz0] using hx0_nonneg
      exact_mod_cast hz0_nonneg_real
    omega
  rw [← hz0]
  exact_mod_cast hz0_le_one

/-- The pure-integer hull of the quadrilateral lies in the
halfspace `x 0 ≤ 1`. -/
lemma hull_subset_first_le_one :
    IntegerHull.hull polyhedron ⊆ {x : Fin 2 → ℝ | x 0 ≤ 1} := by
  rw [hull_eq_convexHull_integerSet]
  refine convexHull_min ?_ ?_
  · -- Integer generators of the hull already satisfy the coordinate bound.
    intro x hx
    exact integerPoint_first_le_one hx.1 hx.2
  · -- The coordinate halfspace is convex, so it contains the whole convex hull.
    intro x hx y hy a b ha hb hab
    dsimp at hx hy ⊢
    nlinarith

/-- The apex lies outside the pure-integer hull. -/
lemma apex_not_mem_hull :
    apex ∉ IntegerHull.hull polyhedron := by
  intro hapex_hull
  -- The previously established hull halfspace excludes the explicit apex.
  have hapex_le_one : apex 0 ≤ 1 :=
    hull_subset_first_le_one hapex_hull
  norm_num [apex] at hapex_le_one

/-- The symmetric quadrilateral layer in the nonnegative quadrant with slanted constraints
`x₂ ≤ 1 + x₁ / q` and `x₁ ≤ 1 + x₂ / q`. -/
@[expose] def layer (q : ℕ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ |
    0 ≤ x 0 ∧
      0 ≤ x 1 ∧
        x 1 ≤ 1 + x 0 / (q : ℝ) ∧
          x 0 ≤ 1 + x 1 / (q : ℝ)}

/-- Membership in `layer q` is equivalent to nonnegativity of both coordinates and the two
slanted inequalities with denominator `q`. -/
theorem mem_layer_iff
    {q : ℕ}
    {x : Fin 2 → ℝ} :
    x ∈ layer q ↔
      0 ≤ x 0 ∧
        0 ≤ x 1 ∧
          x 1 ≤ 1 + x 0 / (q : ℝ) ∧
            x 0 ≤ 1 + x 1 / (q : ℝ) :=
  Iff.rfl

/-- The layer with denominator `4` is the quadrilateral. -/
lemma polyhedron_eq_layer :
    polyhedron = layer 4 := by
  -- Rewrite both presentations to the same four inequalities.
  ext x
  rw [mem_polyhedron_iff, mem_layer_iff]
  constructor <;> intro hx <;> rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  · refine ⟨hx0, hx1, ?_, ?_⟩
    · simpa [show (1 : ℝ) + x 0 / (4 : ℝ) = 1 + (1 / 4 : ℝ) * x 0 by ring] using hx2
    · simpa [show (1 : ℝ) + x 1 / (4 : ℝ) = 1 + (1 / 4 : ℝ) * x 1 by ring] using hx3
  · refine ⟨hx0, hx1, ?_, ?_⟩
    · simpa [show (1 : ℝ) + x 0 / (4 : ℝ) = 1 + (1 / 4 : ℝ) * x 0 by ring] using hx2
    · simpa [show (1 : ℝ) + x 1 / (4 : ℝ) = 1 + (1 / 4 : ℝ) * x 1 by ring] using hx3

/-- The diagonal point with both coordinates `q / (q - 1)`, the top vertex of `layer q`
when `q ≥ 2`. -/
@[expose] def topVertex (q : ℕ) : Fin 2 → ℝ :=
  ![((q : ℝ) / ((q : ℝ) - 1)), ((q : ℝ) / ((q : ℝ) - 1))]

/-- The top vertex already belongs to its layer when `q ≥ 2`. -/
lemma topVertex_mem_layer
    {q : ℕ}
    (hq : 2 ≤ q) :
    topVertex q ∈ layer q := by
  -- The top vertex lies on both slanted facets, so all four inequalities are immediate.
  have hqgt : 1 < q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_trans (by norm_num) hq)
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hqgt' : (1 : ℝ) < q := by exact_mod_cast hqgt
    nlinarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  refine (mem_layer_iff).2 ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 0 < (q : ℝ) / ((q : ℝ) - 1) := by positivity
    simpa [topVertex] using le_of_lt hpos
  · have hpos : 0 < (q : ℝ) / ((q : ℝ) - 1) := by positivity
    simpa [topVertex] using le_of_lt hpos
  · have hfacet :
        (q : ℝ) / ((q : ℝ) - 1) = 1 + ((q : ℝ) / ((q : ℝ) - 1)) / (q : ℝ) := by
      field_simp [hq_ne, hq_sub_ne]
      ring
    simpa [topVertex] using le_of_eq hfacet
  · have hfacet :
        (q : ℝ) / ((q : ℝ) - 1) = 1 + ((q : ℝ) / ((q : ℝ) - 1)) / (q : ℝ) := by
      field_simp [hq_ne, hq_sub_ne]
      ring
    simpa [topVertex] using le_of_eq hfacet

/-- For `q ≥ 2`, the first coordinate of the top vertex of `layer q` exceeds `1`. -/
lemma one_lt_topVertex_first
    {q : ℕ}
    (hq : 2 ≤ q) :
    1 < topVertex q 0 := by
  -- The explicit coordinate is `q / (q - 1)`, which is greater than `1` when `q > 1`.
  have hqgt : 1 < q := by omega
  have hq_ne : (q : ℝ) ≠ 0 := by
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_trans (by norm_num) hq)
    linarith
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hqgt' : (1 : ℝ) < q := by exact_mod_cast hqgt
    nlinarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  simp [topVertex]
  have hmain : 1 < (q : ℝ) / ((q : ℝ) - 1) := by
    field_simp [hq_ne, hq_sub_ne]
    linarith
  simpa using hmain

/-- The origin of the layer quadrilateral. -/
private def origin : Fin 2 → ℝ :=
  ![0, 0]

/-- The axis vertex `(1,0)` of the layer quadrilateral. -/
private def x0AxisVertex : Fin 2 → ℝ :=
  ![1, 0]

/-- The axis vertex `(0,1)` of the layer quadrilateral. -/
private def x1AxisVertex : Fin 2 → ℝ :=
  ![0, 1]

/-- The rational point on the edge from `(0, 1)` to the top vertex when `q ≥ 2`,
with coordinate denominator `q² - q - 1`. -/
private def leftBoundaryPoint (q : ℕ) : Fin 2 → ℝ :=
  ![((q : ℝ) * ((q : ℝ) - 1)) / ((q : ℝ) ^ 2 - (q : ℝ) - 1),
    ((q : ℝ) ^ 2 - 2) / ((q : ℝ) ^ 2 - (q : ℝ) - 1)]

/-- The symmetric point on the edge from `(1,0)` to the current top
vertex. -/
private def rightBoundaryPoint (q : ℕ) : Fin 2 → ℝ :=
  ![((q : ℝ) ^ 2 - 2) / ((q : ℝ) ^ 2 - (q : ℝ) - 1),
    ((q : ℝ) * ((q : ℝ) - 1)) / ((q : ℝ) ^ 2 - (q : ℝ) - 1)]

/-- The split value of the origin is always `0`. -/
private lemma split_dot_origin
    (π : Fin 2 → ℤ) :
    Int.realDotProduct π origin = 0 := by
  -- Only zero coordinates contribute at the origin.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_two]
  simp [origin]

/-- The split value at `(1,0)` is the first split coefficient. -/
private lemma split_dot_x0AxisVertex
    (π : Fin 2 → ℤ) :
    Int.realDotProduct π x0AxisVertex = (π 0 : ℝ) := by
  -- Only the first coordinate survives on the `x₀`-axis vertex.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_two]
  simp [x0AxisVertex]

/-- The split value at `(0,1)` is the second split coefficient. -/
private lemma split_dot_x1AxisVertex
    (π : Fin 2 → ℤ) :
    Int.realDotProduct π x1AxisVertex = (π 1 : ℝ) := by
  -- Only the second coordinate survives on the `x₁`-axis vertex.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_two]
  simp [x1AxisVertex]

/-- The split value at the top vertex depends only on the coefficient
sum `π₀ + π₁`. -/
private lemma split_dot_topVertex
    (π : Fin 2 → ℤ)
    (q : ℕ) :
    Int.realDotProduct π (topVertex q) =
      ((q : ℝ) * ((π 0 + π 1 : ℤ) : ℝ)) / ((q : ℝ) - 1) := by
  -- The two equal top coordinates collapse the dot product to the coefficient sum.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_two]
  simp [topVertex]
  ring

/-- The left boundary point has an explicit split-value
formula with denominator `q² - q - 1`. -/
private lemma split_dot_leftBoundaryPoint
    (π : Fin 2 → ℤ)
    (q : ℕ) :
    Int.realDotProduct π (leftBoundaryPoint q) =
      ((π 0 : ℝ) * (q : ℝ) * ((q : ℝ) - 1) +
          (π 1 : ℝ) * ((q : ℝ) ^ 2 - 2)) /
        ((q : ℝ) ^ 2 - (q : ℝ) - 1) := by
  -- Expand the dot product against the explicit boundary-point coordinates.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_two]
  simp [leftBoundaryPoint]
  ring

/-- The right boundary point has the symmetric split-value
formula with denominator `q² - q - 1`. -/
private lemma split_dot_rightBoundaryPoint
    (π : Fin 2 → ℤ)
    (q : ℕ) :
    Int.realDotProduct π (rightBoundaryPoint q) =
      ((π 0 : ℝ) * ((q : ℝ) ^ 2 - 2) +
          (π 1 : ℝ) * (q : ℝ) * ((q : ℝ) - 1)) /
        ((q : ℝ) ^ 2 - (q : ℝ) - 1) := by
  -- The symmetric boundary-point coordinates give the mirrored formula.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_two]
  simp [rightBoundaryPoint]
  ring

/-- The layer family is convex because it is cut out by affine
halfspaces. -/
lemma layer_convex
    (q : ℕ) :
    Convex ℝ (layer q) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Nonnegativity of the first coordinate is preserved by convex combinations.
    simp [Pi.add_apply, Pi.smul_apply]
    nlinarith
  · -- Nonnegativity of the second coordinate is preserved in the same way.
    simp [Pi.add_apply, Pi.smul_apply]
    nlinarith
  · -- The upper slanted facet inequality is affine in the coordinates.
    have hscaledx : a * x 1 ≤ a * (1 + x 0 / (q : ℝ)) := by
      gcongr
    have hscaledy : b * y 1 ≤ b * (1 + y 0 / (q : ℝ)) := by
      gcongr
    have hsum :
        a * x 1 + b * y 1 ≤
          a * (1 + x 0 / (q : ℝ)) + b * (1 + y 0 / (q : ℝ)) := by
      linarith
    have hrewrite :
        a * (1 + x 0 / (q : ℝ)) + b * (1 + y 0 / (q : ℝ)) =
          1 + (a * x 0 + b * y 0) / (q : ℝ) := by
      calc
        a * (1 + x 0 / (q : ℝ)) + b * (1 + y 0 / (q : ℝ))
            = a + b + (a * x 0 + b * y 0) / (q : ℝ) := by ring
        _ = 1 + (a * x 0 + b * y 0) / (q : ℝ) := by rw [hab]
    simpa only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ge_iff_le] using
      hsum.trans_eq hrewrite
  · -- The lower slanted facet inequality is the symmetric affine estimate.
    have hscaledx : a * x 0 ≤ a * (1 + x 1 / (q : ℝ)) := by
      gcongr
    have hscaledy : b * y 0 ≤ b * (1 + y 1 / (q : ℝ)) := by
      gcongr
    have hsum :
        a * x 0 + b * y 0 ≤
          a * (1 + x 1 / (q : ℝ)) + b * (1 + y 1 / (q : ℝ)) := by
      linarith
    have hrewrite :
        a * (1 + x 1 / (q : ℝ)) + b * (1 + y 1 / (q : ℝ)) =
          1 + (a * x 1 + b * y 1) / (q : ℝ) := by
      calc
        a * (1 + x 1 / (q : ℝ)) + b * (1 + y 1 / (q : ℝ))
            = a + b + (a * x 1 + b * y 1) / (q : ℝ) := by ring
        _ = 1 + (a * x 1 + b * y 1) / (q : ℝ) := by rw [hab]
    simpa only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ge_iff_le] using
      hsum.trans_eq hrewrite

/-- The three integral vertices lie in every layer with denominator at
least `2`. -/
private lemma axisVertices_mem_layer
    {q : ℕ}
    (hq : 2 ≤ q) :
    origin ∈ layer q ∧
      x0AxisVertex ∈ layer q ∧
        x1AxisVertex ∈ layer q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (lt_trans (by norm_num) hq)
  refine ⟨?_, ?_, ?_⟩
  · -- The origin satisfies all four defining inequalities trivially.
    refine (mem_layer_iff).2 ?_
    norm_num [origin]
  · -- The axis vertex `(1,0)` only uses positivity of `q` for the slanted upper bound.
    refine (mem_layer_iff).2 ?_
    refine ⟨by norm_num [x0AxisVertex],
      by norm_num [x0AxisVertex], ?_, ?_⟩
    · have hfacet : (0 : ℝ) ≤ 1 + 1 / (q : ℝ) := by
        positivity
      simpa [x0AxisVertex] using hfacet
    · norm_num [x0AxisVertex]
  · -- The symmetric axis vertex `(0,1)` is handled identically.
    refine (mem_layer_iff).2 ?_
    refine ⟨by norm_num [x1AxisVertex],
      by norm_num [x1AxisVertex], ?_, ?_⟩
    · norm_num [x1AxisVertex]
    · have hfacet : (0 : ℝ) ≤ 1 + 1 / (q : ℝ) := by
        positivity
      simpa [x1AxisVertex] using hfacet

/-- The denominator used by the opposite-edge bridge points is
strictly positive once `q ≥ 2`. -/
private lemma boundaryPoint_denom_pos
    {q : ℕ}
    (hq : 2 ≤ q) :
    0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 := by
  -- The boundary-point denominator is `q² - q - 1`, which is already positive at `q = 2`.
  have hq_real : (2 : ℝ) ≤ q := by
    exact_mod_cast hq
  nlinarith

/-- For `q ≥ 2`, the left boundary point is the stated affine interpolation of `(0, 1)`
and the top vertex with parameter `(q - 1)² / (q² - q - 1)`. -/
private lemma leftBoundaryPoint_eq_lineMap
    {q : ℕ}
    (hq : 2 ≤ q) :
    leftBoundaryPoint q =
      AffineMap.lineMap
        x1AxisVertex
        (topVertex q)
        (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - (q : ℝ) - 1)) := by
  have hq_real : (2 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hq_sub_pos : 0 < (q : ℝ) - 1 := by
    nlinarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by
    linarith
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
    boundaryPoint_denom_pos hq
  have hden_ne : (q : ℝ) ^ 2 - (q : ℝ) - 1 ≠ 0 := by
    linarith
  ext i
  fin_cases i
  · -- The first coordinate is the top-vertex coordinate scaled by the line-map parameter.
    simp [AffineMap.lineMap_apply_module, leftBoundaryPoint,
      x1AxisVertex, topVertex]
    field_simp [hq_sub_ne, hden_ne]
  · -- The second coordinate also keeps the `1 - t` contribution coming from `(0,1)`.
    have hcoord :
        leftBoundaryPoint q 1 =
          (AffineMap.lineMap
            x1AxisVertex
            (topVertex q)
            (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - (q : ℝ) - 1))) 1 := by
      have hden_alt_ne : (q : ℝ) * ((q : ℝ) - 1) - 1 ≠ 0 := by
        intro hzero
        apply hden_ne
        nlinarith
      -- Clearing the live denominator spelling reduces the coordinate equality to a polynomial.
      simp [AffineMap.lineMap_apply_module, leftBoundaryPoint,
        x1AxisVertex, topVertex]
      field_simp [hq_sub_ne, hden_alt_ne]
      ring
    simpa using hcoord

/-- For `q ≥ 2`, the right boundary point is the stated affine interpolation of `(1, 0)`
and the top vertex with parameter `(q - 1)² / (q² - q - 1)`. -/
private lemma rightBoundaryPoint_eq_lineMap
    {q : ℕ}
    (hq : 2 ≤ q) :
    rightBoundaryPoint q =
      AffineMap.lineMap
        x0AxisVertex
        (topVertex q)
        (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - (q : ℝ) - 1)) := by
  have hq_real : (2 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hq_sub_pos : 0 < (q : ℝ) - 1 := by
    nlinarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by
    linarith
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
    boundaryPoint_denom_pos hq
  have hden_ne : (q : ℝ) ^ 2 - (q : ℝ) - 1 ≠ 0 := by
    linarith
  ext i
  fin_cases i
  · -- The first coordinate keeps the `1 - t` contribution from `(1,0)`.
    have hcoord :
        rightBoundaryPoint q 0 =
          (AffineMap.lineMap
            x0AxisVertex
            (topVertex q)
            (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - (q : ℝ) - 1))) 0 := by
      have hden_alt_ne : (q : ℝ) * ((q : ℝ) - 1) - 1 ≠ 0 := by
        intro hzero
        apply hden_ne
        nlinarith
      -- The symmetric coordinate identity has the same denominator after swapping coordinates.
      simp [AffineMap.lineMap_apply_module, rightBoundaryPoint,
        x0AxisVertex, topVertex]
      field_simp [hq_sub_ne, hden_alt_ne]
      ring
    simpa using hcoord
  · -- The second coordinate is the scaled top-vertex coordinate by symmetry.
    simp [AffineMap.lineMap_apply_module, rightBoundaryPoint,
      x0AxisVertex, topVertex]
    field_simp [hq_sub_ne, hden_ne]

/-- The left bridge point lies on the opposite edge joining
`(0,1)` to the current top vertex. -/
private lemma leftBoundaryPoint_mem_segment
    {q : ℕ}
    (hq : 2 ≤ q) :
    leftBoundaryPoint q ∈
      segment ℝ x1AxisVertex (topVertex q) := by
  -- Use the explicit `lineMap` parameter and verify that it lies in `[0, 1]`.
  rw [segment_eq_image_lineMap]
  refine ⟨((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - (q : ℝ) - 1), ?_, ?_⟩
  · have hden : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
      boundaryPoint_denom_pos hq
    have hq_real : (2 : ℝ) ≤ q := by
      exact_mod_cast hq
    refine ⟨?_, ?_⟩
    · exact div_nonneg (sq_nonneg _) hden.le
    · rw [div_le_one hden]
      nlinarith
  · simpa using (leftBoundaryPoint_eq_lineMap hq).symm

/-- The right bridge point lies on the opposite edge joining
`(1,0)` to the current top vertex. -/
private lemma rightBoundaryPoint_mem_segment
    {q : ℕ}
    (hq : 2 ≤ q) :
    rightBoundaryPoint q ∈
      segment ℝ x0AxisVertex (topVertex q) := by
  -- The symmetric bridge point uses the same parameter on the opposite edge.
  rw [segment_eq_image_lineMap]
  refine ⟨((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - (q : ℝ) - 1), ?_, ?_⟩
  · have hden : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
      boundaryPoint_denom_pos hq
    have hq_real : (2 : ℝ) ≤ q := by
      exact_mod_cast hq
    refine ⟨?_, ?_⟩
    · exact div_nonneg (sq_nonneg _) hden.le
    · rw [div_le_one hden]
      nlinarith
  · simpa using (rightBoundaryPoint_eq_lineMap hq).symm

/-- Convexity of the layer keeps the left bridge point inside
`layer q`. -/
private lemma leftBoundaryPoint_mem_layer
    {q : ℕ}
    (hq : 2 ≤ q) :
    leftBoundaryPoint q ∈ layer q := by
  -- The boundary point lies on an edge between two already feasible vertices.
  have haxes := axisVertices_mem_layer hq
  have hx1Layer : x1AxisVertex ∈ layer q := haxes.2.2
  have htopLayer : topVertex q ∈ layer q :=
    topVertex_mem_layer hq
  exact (layer_convex q).segment_subset
    hx1Layer
    htopLayer
    (leftBoundaryPoint_mem_segment hq)

/-- Convexity of the layer keeps the right bridge point inside
`layer q`. -/
private lemma rightBoundaryPoint_mem_layer
    {q : ℕ}
    (hq : 2 ≤ q) :
    rightBoundaryPoint q ∈ layer q := by
  -- The symmetric bridge point lies on the opposite feasible edge.
  have haxes := axisVertices_mem_layer hq
  have hx0Layer : x0AxisVertex ∈ layer q := haxes.2.1
  have htopLayer : topVertex q ∈ layer q :=
    topVertex_mem_layer hq
  exact (layer_convex q).segment_subset
    hx0Layer
    htopLayer
    (rightBoundaryPoint_mem_segment hq)

/-- The next top vertex lies on the segment from the left
bridge point to `(1,0)`. -/
private lemma nextTopVertex_eq_leftBoundaryLineMap
    {q : ℕ}
    (hq : 4 ≤ q) :
    topVertex (q ^ 2 - 2) =
      AffineMap.lineMap
        (leftBoundaryPoint q)
        x0AxisVertex
        (((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3)) := by
  have hq2 : 2 ≤ q := by
    omega
  have hq_real : (4 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hq_sub_pos : 0 < (q : ℝ) - 1 := by
    nlinarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by
    linarith
  have hboundary_den_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
    boundaryPoint_denom_pos hq2
  have hboundary_den_ne : (q : ℝ) ^ 2 - (q : ℝ) - 1 ≠ 0 := by
    linarith
  have hnext_den_pos : 0 < (q : ℝ) ^ 2 - 3 := by
    nlinarith
  have hnext_den_ne : (q : ℝ) ^ 2 - 3 ≠ 0 := by
    linarith
  have hsq_lower : 2 ≤ q ^ 2 := by
    have hq_one : 1 ≤ q := by
      omega
    have hq_le_sq : q ≤ q ^ 2 := by
      simpa [pow_two, Nat.mul_comm] using (Nat.mul_le_mul_left q hq_one)
    exact le_trans (by omega) hq_le_sq
  -- Express the next top coordinate as a real quotient before clearing denominators.
  ext i
  fin_cases i
  · -- The first coordinate mixes the boundary-point coordinate with the axis endpoint.
    have hcoord :
        topVertex (q ^ 2 - 2) 0 =
          (AffineMap.lineMap
            (leftBoundaryPoint q)
            x0AxisVertex
            (((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3))) 0 := by
      have htop_den :
          (q : ℝ) ^ 2 - 2 - 1 = (q : ℝ) ^ 2 - 3 := by
        ring
      have hboundary_den_alt_ne : (q : ℝ) * ((q : ℝ) - 1) - 1 ≠ 0 := by
        intro hzero
        apply hboundary_den_ne
        nlinarith
      -- Clear the `q * (q - 1) - 1` denominator spelling before the polynomial normalization.
      simp [AffineMap.lineMap_apply_module, topVertex,
        leftBoundaryPoint, x0AxisVertex, Nat.cast_sub hsq_lower,
        htop_den]
      field_simp [hq_sub_ne, hboundary_den_alt_ne, hnext_den_ne]
      ring
    simpa using hcoord
  · -- The second coordinate is the old boundary height scaled by `1 - t`.
    have hcoord :
        topVertex (q ^ 2 - 2) 1 =
          (AffineMap.lineMap
            (leftBoundaryPoint q)
            x0AxisVertex
            (((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3))) 1 := by
      have htop_den :
          (q : ℝ) ^ 2 - 2 - 1 = (q : ℝ) ^ 2 - 3 := by
        ring
      have hboundary_den_alt_ne : (q : ℝ) * ((q : ℝ) - 1) - 1 ≠ 0 := by
        intro hzero
        apply hboundary_den_ne
        nlinarith
      -- The second coordinate uses the same denominator shape with no contribution from `(1,0)`.
      simp [AffineMap.lineMap_apply_module, topVertex,
        leftBoundaryPoint, x0AxisVertex, Nat.cast_sub hsq_lower,
        htop_den]
      field_simp [hq_sub_ne, hboundary_den_alt_ne, hnext_den_ne]
      ring
    simpa using hcoord

/-- The next top vertex lies on the symmetric segment from the
right bridge point to `(0,1)`. -/
private lemma nextTopVertex_eq_rightBoundaryLineMap
    {q : ℕ}
    (hq : 4 ≤ q) :
    topVertex (q ^ 2 - 2) =
      AffineMap.lineMap
        (rightBoundaryPoint q)
        x1AxisVertex
        (((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3)) := by
  have hq2 : 2 ≤ q := by
    omega
  have hq_real : (4 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hq_sub_pos : 0 < (q : ℝ) - 1 := by
    nlinarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by
    linarith
  have hboundary_den_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
    boundaryPoint_denom_pos hq2
  have hboundary_den_ne : (q : ℝ) ^ 2 - (q : ℝ) - 1 ≠ 0 := by
    linarith
  have hnext_den_pos : 0 < (q : ℝ) ^ 2 - 3 := by
    nlinarith
  have hnext_den_ne : (q : ℝ) ^ 2 - 3 ≠ 0 := by
    linarith
  have hsq_lower : 2 ≤ q ^ 2 := by
    have hq_one : 1 ≤ q := by
      omega
    have hq_le_sq : q ≤ q ^ 2 := by
      simpa [pow_two, Nat.mul_comm] using (Nat.mul_le_mul_left q hq_one)
    exact le_trans (by omega) hq_le_sq
  -- The symmetric next-apex identity uses the same denominator normalization after swapping
  -- coordinates and the axis endpoint.
  ext i
  fin_cases i
  · -- The first coordinate is now the boundary-point coordinate scaled by `1 - t`.
    have hcoord :
        topVertex (q ^ 2 - 2) 0 =
          (AffineMap.lineMap
            (rightBoundaryPoint q)
            x1AxisVertex
            (((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3))) 0 := by
      have htop_den :
          (q : ℝ) ^ 2 - 2 - 1 = (q : ℝ) ^ 2 - 3 := by
        ring
      have hboundary_den_alt_ne : (q : ℝ) * ((q : ℝ) - 1) - 1 ≠ 0 := by
        intro hzero
        apply hboundary_den_ne
        nlinarith
      -- The symmetric first coordinate has the same live denominator spelling.
      simp [AffineMap.lineMap_apply_module, topVertex,
        rightBoundaryPoint, x1AxisVertex, Nat.cast_sub hsq_lower,
        htop_den]
      field_simp [hq_sub_ne, hboundary_den_alt_ne, hnext_den_ne]
      ring
    simpa using hcoord
  · -- The second coordinate mixes the boundary-point coordinate with the axis endpoint.
    have hcoord :
        topVertex (q ^ 2 - 2) 1 =
          (AffineMap.lineMap
            (rightBoundaryPoint q)
            x1AxisVertex
            (((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3))) 1 := by
      have htop_den :
          (q : ℝ) ^ 2 - 2 - 1 = (q : ℝ) ^ 2 - 3 := by
        ring
      have hboundary_den_alt_ne : (q : ℝ) * ((q : ℝ) - 1) - 1 ≠ 0 := by
        intro hzero
        apply hboundary_den_ne
        nlinarith
      -- The symmetric second coordinate again clears by matching the live denominator syntax.
      simp [AffineMap.lineMap_apply_module, topVertex,
        rightBoundaryPoint, x1AxisVertex, Nat.cast_sub hsq_lower,
        htop_den]
      field_simp [hq_sub_ne, hboundary_den_alt_ne, hnext_den_ne]
      ring
    simpa using hcoord

/-- The next top vertex lies on the segment from the left boundary point to `(1, 0)`. -/
private lemma nextTopVertex_mem_leftBoundarySegment
    {q : ℕ}
    (hq : 4 ≤ q) :
    topVertex (q ^ 2 - 2) ∈
      segment ℝ (leftBoundaryPoint q) x0AxisVertex := by
  -- The explicit interpolation parameter stays in `[0, 1]` once `q ≥ 4`.
  rw [segment_eq_image_lineMap]
  refine ⟨((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3), ?_, ?_⟩
  · have hq_real : (4 : ℝ) ≤ q := by
      exact_mod_cast hq
    have hden : 0 < (q : ℝ) ^ 2 - 3 := by
      nlinarith
    refine ⟨?_, ?_⟩
    · exact div_nonneg (by nlinarith) hden.le
    · rw [div_le_one hden]
      nlinarith
  · simpa using (nextTopVertex_eq_leftBoundaryLineMap hq).symm

/-- The next top vertex lies on the segment from the right boundary point to `(0, 1)`. -/
private lemma nextTopVertex_mem_rightBoundarySegment
    {q : ℕ}
    (hq : 4 ≤ q) :
    topVertex (q ^ 2 - 2) ∈
      segment ℝ (rightBoundaryPoint q) x1AxisVertex := by
  -- The same parameter gives the symmetric segment containment.
  rw [segment_eq_image_lineMap]
  refine ⟨((q : ℝ) - 2) / ((q : ℝ) ^ 2 - 3), ?_, ?_⟩
  · have hq_real : (4 : ℝ) ≤ q := by
      exact_mod_cast hq
    have hden : 0 < (q : ℝ) ^ 2 - 3 := by
      nlinarith
    refine ⟨?_, ?_⟩
    · exact div_nonneg (by nlinarith) hden.le
    · rw [div_le_one hden]
      nlinarith
  · simpa using (nextTopVertex_eq_rightBoundaryLineMap hq).symm

/-- Every layer point lies in one of the two triangles spanned by the
origin, one axis vertex, and the top vertex. -/
private lemma layer_subset_triangleUnion
    {q : ℕ}
    (hq : 2 ≤ q)
    {x : Fin 2 → ℝ}
    (hx : x ∈ layer q) :
    x ∈ convexHull ℝ
          (Set.range fun i : Fin 3 ↦
            match i with
            | 0 => origin
            | 1 => x0AxisVertex
            | _ => topVertex q) ∨
      x ∈ convexHull ℝ
          (Set.range fun i : Fin 3 ↦
            match i with
            | 0 => origin
            | 1 => x1AxisVertex
            | _ => topVertex q) := by
  rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (lt_trans (by norm_num) hq)
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    linarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  by_cases hcase : x 1 ≤ x 0
  · left
    let w : Fin 3 → ℝ
      | 0 => 1 - x 0 + x 1 / (q : ℝ)
      | 1 => x 0 - x 1
      | _ => x 1 * (((q : ℝ) - 1) / (q : ℝ))
    have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
      intro i
      fin_cases i
      · simp [w]
        nlinarith
      · simp [w]
        linarith
      · have hratio_nonneg : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
          positivity
        simpa [w] using mul_nonneg hx1 hratio_nonneg
    have hw_sum : ∑ i, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      field_simp [hq_ne]
      ring
    -- These barycentric coordinates reconstruct `x` inside the triangle
    -- `{origin, (1,0), topVertex q}`.
    refine mem_convexHull_of_exists_fintype w
      (fun i : Fin 3 ↦
        match i with
        | 0 => origin
        | 1 => x0AxisVertex
        | _ => topVertex q)
      hw_nonneg hw_sum (fun i ↦ Set.mem_range_self i) ?_
    ext j
    fin_cases j
    · simp [w, origin, x0AxisVertex,
        topVertex, Fin.sum_univ_three]
      field_simp [hq_ne, hq_sub_ne]
      ring
    · simp [w, origin, x0AxisVertex,
        topVertex, Fin.sum_univ_three]
      field_simp [hq_ne, hq_sub_ne]
  · right
    have hcase' : x 0 ≤ x 1 := by linarith
    let w : Fin 3 → ℝ
      | 0 => 1 - x 1 + x 0 / (q : ℝ)
      | 1 => x 1 - x 0
      | _ => x 0 * (((q : ℝ) - 1) / (q : ℝ))
    have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
      intro i
      fin_cases i
      · simp [w]
        nlinarith
      · simp [w]
        linarith
      · have hratio_nonneg : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
          positivity
        simpa [w] using mul_nonneg hx0 hratio_nonneg
    have hw_sum : ∑ i, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      field_simp [hq_ne]
      ring
    -- The symmetric barycentric formula places `x` in the triangle
    -- `{origin, (0,1), topVertex q}`.
    refine mem_convexHull_of_exists_fintype w
      (fun i : Fin 3 ↦
        match i with
        | 0 => origin
        | 1 => x1AxisVertex
        | _ => topVertex q)
      hw_nonneg hw_sum (fun i ↦ Set.mem_range_self i) ?_
    ext j
    fin_cases j
    · simp [w, origin, x1AxisVertex,
        topVertex, Fin.sum_univ_three]
      field_simp [hq_ne, hq_sub_ne]
    · simp [w, origin, x1AxisVertex,
        topVertex, Fin.sum_univ_three]
      field_simp [hq_ne, hq_sub_ne]
      ring

/-- Once the origin is on the lower side and the top vertex stays in
the split strip, any upper-branch witness forces one axis vertex onto the upper side as well. -/
private lemma upperWitness_forces_axisUpper
    {q : ℕ}
    (hq : 4 ≤ q)
    {π : Fin 2 → ℤ}
    {π0 : ℤ}
    (horigin :
      origin ∈ split_branch_lower (layer q) π π0)
    (htop_strip :
      topVertex q ∈ split_strip π π0)
    (hupper_nonempty :
      Set.Nonempty (split_branch_upper (layer q) π π0)) :
    x0AxisVertex ∈ split_branch_upper (layer q) π π0 ∨
      x1AxisVertex ∈ split_branch_upper (layer q) π π0 := by
  -- The triangle cover transfers the strict split inequalities from vertices to the witness.
  have hq2 : 2 ≤ q := by omega
  have haxes := axisVertices_mem_layer hq2
  have hx0Layer : x0AxisVertex ∈ layer q := haxes.2.1
  have hx1Layer : x1AxisVertex ∈ layer q := haxes.2.2
  rcases (mem_split_branch_lower_iff).1 horigin with ⟨_, horigin_lower⟩
  rcases (mem_split_strip_iff).1 htop_strip with ⟨_, htop_upper_strict⟩
  rcases hupper_nonempty with ⟨y, hyUpper⟩
  rcases (mem_split_branch_upper_iff).1 hyUpper with ⟨hyLayer, hyUpperIneq⟩
  rcases layer_subset_triangleUnion hq2 hyLayer with hyTri | hyTri
  · by_cases hx0Upper :
        x0AxisVertex ∈ split_branch_upper (layer q) π π0
    · exact Or.inl hx0Upper
    · have horigin_strict :
          origin ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        -- The lower branch bound is strictly below the upper split threshold.
        change Int.realDotProduct π origin < (π0 : ℝ) + 1
        linarith
      have hx0_strict :
          x0AxisVertex ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        -- If the axis vertex were not strictly below `π₀ + 1`, it would already be upper.
        have hx0_not_upper_ineq : ¬ (π0 : ℝ) + 1 ≤ Int.realDotProduct π x0AxisVertex := by
          intro hx0_upper_ineq
          exact hx0Upper ((mem_split_branch_upper_iff).2 ⟨hx0Layer, hx0_upper_ineq⟩)
        exact lt_of_not_ge hx0_not_upper_ineq
      have htop_strict :
          topVertex q ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        exact htop_upper_strict
      have hy_strict :
          y ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        -- Convexity of the strict halfspace propagates the vertex inequalities to the witness.
        refine convexHull_min ?_ (split_dot_strict_upper_halfspace_convex π π0) hyTri
        rintro z ⟨i, rfl⟩
        fin_cases i
        · exact horigin_strict
        · exact hx0_strict
        · exact htop_strict
      have hy_upper_strict : Int.realDotProduct π y < (π0 : ℝ) + 1 := hy_strict
      linarith
  · by_cases hx1Upper :
        x1AxisVertex ∈ split_branch_upper (layer q) π π0
    · exact Or.inr hx1Upper
    · have horigin_strict :
          origin ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        -- The origin remains strictly below the upper split threshold.
        change Int.realDotProduct π origin < (π0 : ℝ) + 1
        linarith
      have hx1_strict :
          x1AxisVertex ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        -- If the other axis vertex were not strict, it would already be an upper witness.
        have hx1_not_upper_ineq : ¬ (π0 : ℝ) + 1 ≤ Int.realDotProduct π x1AxisVertex := by
          intro hx1_upper_ineq
          exact hx1Upper ((mem_split_branch_upper_iff).2 ⟨hx1Layer, hx1_upper_ineq⟩)
        exact lt_of_not_ge hx1_not_upper_ineq
      have htop_strict :
          topVertex q ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        exact htop_upper_strict
      have hy_strict :
          y ∈ {x : Fin 2 → ℝ | Int.realDotProduct π x < (π0 : ℝ) + 1} := by
        -- The symmetric triangle argument forces the witness below `π₀ + 1`.
        refine convexHull_min ?_ (split_dot_strict_upper_halfspace_convex π π0) hyTri
        rintro z ⟨i, rfl⟩
        fin_cases i
        · exact horigin_strict
        · exact hx1_strict
        · exact htop_strict
      have hy_upper_strict : Int.realDotProduct π y < (π0 : ℝ) + 1 := hy_strict
      linarith

/-- The strip condition forces a quotient-remainder normal form for the
integer threshold `π₀`, and hence fixes the top split coefficient sum. -/
private lemma stripThreshold_quotientRemainder
    {q : ℕ}
    (hq : 4 ≤ q)
    {π : Fin 2 → ℤ}
    {π0 : ℤ}
    (horigin :
      origin ∈ split_branch_lower (layer q) π π0)
    (htop_strip :
      topVertex q ∈ split_strip π π0) :
    0 ≤ π0 / (q : ℤ) ∧
      1 ≤ π0 % (q : ℤ) ∧
      π0 % (q : ℤ) ≤ (q : ℤ) - 2 ∧
      π 0 + π 1 = π0 - π0 / (q : ℤ) := by
  rcases (mem_split_branch_lower_iff).1 horigin with ⟨_, horigin_lower⟩
  rcases (mem_split_strip_iff).1 htop_strip with ⟨htop_lower, htop_upper⟩
  rw [split_dot_origin] at horigin_lower
  rw [split_dot_topVertex] at htop_lower htop_upper
  set a : ℤ := π0 / (q : ℤ)
  set r : ℤ := π0 % (q : ℤ)
  set m : ℤ := π 0 + π 1
  have hq_int_pos : 0 < (q : ℤ) := by
    exact_mod_cast (show 0 < q by omega)
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq_gt_one : (1 : ℝ) < q := by
      exact_mod_cast (show 1 < q by omega)
    linarith
  have hpi0_nonneg : 0 ≤ π0 := by
    exact_mod_cast horigin_lower
  have hm_lower_real :
      (π0 : ℝ) * ((q : ℝ) - 1) < (q : ℝ) * (m : ℝ) := by
    have htop_lower' :
        (π0 : ℝ) < (q : ℝ) * (m : ℝ) / ((q : ℝ) - 1) := by
      simpa [m] using htop_lower
    rw [lt_div_iff₀ hq_sub_pos] at htop_lower'
    simpa [mul_comm, mul_left_comm, mul_assoc] using htop_lower'
  have hm_upper_real :
      (q : ℝ) * (m : ℝ) < (((π0 + 1 : ℤ) : ℝ) * ((q : ℝ) - 1)) := by
    have htop_upper' :
        (q : ℝ) * (m : ℝ) / ((q : ℝ) - 1) < (π0 : ℝ) + 1 := by
      simpa [m] using htop_upper
    rw [div_lt_iff₀ hq_sub_pos] at htop_upper'
    simpa [mul_comm, mul_left_comm, mul_assoc] using htop_upper'
  have hm_lower :
      π0 * ((q : ℤ) - 1) + 1 ≤ (q : ℤ) * m := by
    have hm_lower_int : π0 * ((q : ℤ) - 1) < (q : ℤ) * m := by
      exact_mod_cast hm_lower_real
    omega
  have hm_upper :
      (q : ℤ) * m ≤ π0 * ((q : ℤ) - 1) + ((q : ℤ) - 2) := by
    have hm_upper_int : (q : ℤ) * m < (π0 + 1) * ((q : ℤ) - 1) := by
      exact_mod_cast hm_upper_real
    have hm_upper_step : (q : ℤ) * m + 1 ≤ (π0 + 1) * ((q : ℤ) - 1) := by
      omega
    nlinarith
  have hdivmod : (q : ℤ) * a + r = π0 := by
    simpa [a, r] using (Int.mul_ediv_add_emod π0 (q : ℤ))
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact Int.emod_nonneg _ (by omega)
  have hr_lt : r < (q : ℤ) := by
    dsimp [r]
    exact Int.emod_lt_of_pos _ hq_int_pos
  have hcandidate :
      (q : ℤ) * (π0 - a) = π0 * ((q : ℤ) - 1) + r := by
    nlinarith [hdivmod]
  let k : ℤ := m - (π0 - a)
  have hk_lower : -((q : ℤ) - 1) ≤ (q : ℤ) * k := by
    have hstep : 1 - r ≤ (q : ℤ) * k := by
      nlinarith [hm_lower, hcandidate]
    nlinarith
  have hk_upper : (q : ℤ) * k ≤ (q : ℤ) - 2 := by
    have hstep : (q : ℤ) * k ≤ (q : ℤ) - 2 - r := by
      nlinarith [hm_upper, hcandidate]
    nlinarith
  have hk_zero : k = 0 := by
    by_cases hk_pos : 0 < k
    · have hq_le : (q : ℤ) ≤ (q : ℤ) * k := by
        nlinarith
      linarith
    · by_cases hk_neg : k < 0
      · have hk_le_neg_q : (q : ℤ) * k ≤ -(q : ℤ) := by
          nlinarith
        linarith
      · omega
  have hm_eq : m = π0 - a := by
    have hk_zero' : m - (π0 - a) = 0 := by
      simpa [k] using hk_zero
    omega
  have hqm :
      (q : ℤ) * m = π0 * ((q : ℤ) - 1) + r := by
    nlinarith [hm_eq, hcandidate]
  have hr_lower : 1 ≤ r := by
    nlinarith [hm_lower, hqm]
  have hr_upper : r ≤ (q : ℤ) - 2 := by
    nlinarith [hm_upper, hqm]
  have ha_nonneg : 0 ≤ a := by
    by_contra ha_neg
    have ha_le : a ≤ -1 := by omega
    have hpi0_neg : π0 < 0 := by
      nlinarith [hdivmod, hr_lt, ha_le]
    exact (not_lt_of_ge hpi0_nonneg) hpi0_neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [a] using ha_nonneg
  · simpa [r] using hr_lower
  · simpa [r] using hr_upper
  · simpa [a, m] using hm_eq

/-- In normalized split position, if `(1,0)` is on the upper branch,
then the left boundary point is forced onto the lower branch. -/
private lemma leftBoundaryPoint_mem_lower_of_normalized
    {q : ℕ}
    (hq : 4 ≤ q)
    {π : Fin 2 → ℤ}
    {π0 : ℤ}
    (horigin :
      origin ∈ split_branch_lower (layer q) π π0)
    (htop_strip :
      topVertex q ∈ split_strip π π0)
    (hx0_upper :
      x0AxisVertex ∈ split_branch_upper (layer q) π π0) :
    leftBoundaryPoint q ∈ split_branch_lower (layer q) π π0 := by
  have hq2 : 2 ≤ q := by omega
  have hleft_mem : leftBoundaryPoint q ∈ layer q :=
    leftBoundaryPoint_mem_layer hq2
  rcases (mem_split_branch_upper_iff).1 hx0_upper with ⟨_, hx0_upper_ineq⟩
  rcases stripThreshold_quotientRemainder hq horigin htop_strip with
    ⟨ha_nonneg, hr_lower, hr_upper, hm_eq⟩
  have hx0_upper_int : π0 + 1 ≤ π 0 := by
    rw [split_dot_x0AxisVertex] at hx0_upper_ineq
    exact_mod_cast hx0_upper_ineq
  set a : ℤ := π0 / (q : ℤ)
  set r : ℤ := π0 % (q : ℤ)
  have hpi0_decomp : π0 = (q : ℤ) * a + r := by
    simpa [a, r] using (Int.mul_ediv_add_emod π0 (q : ℤ)).symm
  have hm_eq' : π 0 + π 1 = π0 - a := by
    simpa [a] using hm_eq
  have hp1_upper : π 1 ≤ -a - 1 := by
    omega
  refine (mem_split_branch_lower_iff).2 ⟨hleft_mem, ?_⟩
  -- Rewrite the boundary-point split value and bound its numerator using the forced negative
  -- second coefficient.
  rw [split_dot_leftBoundaryPoint]
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
    boundaryPoint_denom_pos hq2
  refine (div_le_iff₀ hden_pos).2 ?_
  have hnum_int :
      π 0 * (q : ℤ) * ((q : ℤ) - 1) + π 1 * ((q : ℤ) ^ 2 - 2) ≤
        π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) := by
    have hq_sub_two_nonneg : 0 ≤ (q : ℤ) - 2 := by
      omega
    have hrewrite :
        π 0 * (q : ℤ) * ((q : ℤ) - 1) + π 1 * ((q : ℤ) ^ 2 - 2) =
          (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + π 1 * ((q : ℤ) - 2) := by
      nlinarith [hm_eq']
    rw [hrewrite]
    have hbound1 :
        (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + π 1 * ((q : ℤ) - 2) ≤
          (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2) := by
      nlinarith [hp1_upper, hq_sub_two_nonneg]
    have hbound2 :
        (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2) ≤
          π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) := by
      have hq_add_one_nonneg : 0 ≤ (q : ℤ) + 1 := by
        omega
      have hrem_nonneg : 0 ≤ (q : ℤ) - 2 - r := by
        omega
      have hdiff :
          π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) -
              ((π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2)) =
            a * ((q : ℤ) - 2) * ((q : ℤ) + 1) + ((q : ℤ) - 2 - r) := by
        nlinarith [hpi0_decomp]
      have hprod_nonneg : 0 ≤ a * ((q : ℤ) - 2) * ((q : ℤ) + 1) := by
        have hmul_nonneg : 0 ≤ a * ((q : ℤ) - 2) := by
          exact mul_nonneg ha_nonneg hq_sub_two_nonneg
        exact mul_nonneg hmul_nonneg hq_add_one_nonneg
      have hdiff_nonneg :
          0 ≤ π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) -
              ((π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2)) := by
        rw [hdiff]
        nlinarith
      linarith
    exact hbound1.trans hbound2
  exact_mod_cast hnum_int

/-- In normalized split position, if `(0,1)` is on the upper branch,
then the right boundary point is forced onto the lower branch. -/
private lemma rightBoundaryPoint_mem_lower_of_normalized
    {q : ℕ}
    (hq : 4 ≤ q)
    {π : Fin 2 → ℤ}
    {π0 : ℤ}
    (horigin :
      origin ∈ split_branch_lower (layer q) π π0)
    (htop_strip :
      topVertex q ∈ split_strip π π0)
    (hx1_upper :
      x1AxisVertex ∈ split_branch_upper (layer q) π π0) :
    rightBoundaryPoint q ∈ split_branch_lower (layer q) π π0 := by
  have hq2 : 2 ≤ q := by omega
  have hright_mem : rightBoundaryPoint q ∈ layer q :=
    rightBoundaryPoint_mem_layer hq2
  rcases (mem_split_branch_upper_iff).1 hx1_upper with ⟨_, hx1_upper_ineq⟩
  rcases stripThreshold_quotientRemainder hq horigin htop_strip with
    ⟨ha_nonneg, hr_lower, hr_upper, hm_eq⟩
  have hx1_upper_int : π0 + 1 ≤ π 1 := by
    rw [split_dot_x1AxisVertex] at hx1_upper_ineq
    exact_mod_cast hx1_upper_ineq
  set a : ℤ := π0 / (q : ℤ)
  set r : ℤ := π0 % (q : ℤ)
  have hpi0_decomp : π0 = (q : ℤ) * a + r := by
    simpa [a, r] using (Int.mul_ediv_add_emod π0 (q : ℤ)).symm
  have hm_eq' : π 0 + π 1 = π0 - a := by
    simpa [a] using hm_eq
  have hp0_upper : π 0 ≤ -a - 1 := by
    omega
  refine (mem_split_branch_lower_iff).2 ⟨hright_mem, ?_⟩
  -- Use the symmetric boundary-point formula and the forced negative first coefficient.
  rw [split_dot_rightBoundaryPoint]
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 :=
    boundaryPoint_denom_pos hq2
  refine (div_le_iff₀ hden_pos).2 ?_
  have hnum_int :
      π 0 * ((q : ℤ) ^ 2 - 2) + π 1 * (q : ℤ) * ((q : ℤ) - 1) ≤
        π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) := by
    have hq_sub_two_nonneg : 0 ≤ (q : ℤ) - 2 := by
      omega
    have hrewrite :
        π 0 * ((q : ℤ) ^ 2 - 2) + π 1 * (q : ℤ) * ((q : ℤ) - 1) =
          (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + π 0 * ((q : ℤ) - 2) := by
      nlinarith [hm_eq']
    rw [hrewrite]
    have hbound1 :
        (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + π 0 * ((q : ℤ) - 2) ≤
          (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2) := by
      nlinarith [hp0_upper, hq_sub_two_nonneg]
    have hbound2 :
        (π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2) ≤
          π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) := by
      have hq_add_one_nonneg : 0 ≤ (q : ℤ) + 1 := by
        omega
      have hrem_nonneg : 0 ≤ (q : ℤ) - 2 - r := by
        omega
      have hdiff :
          π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) -
              ((π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2)) =
            a * ((q : ℤ) - 2) * ((q : ℤ) + 1) + ((q : ℤ) - 2 - r) := by
        nlinarith [hpi0_decomp]
      have hprod_nonneg : 0 ≤ a * ((q : ℤ) - 2) * ((q : ℤ) + 1) := by
        have hmul_nonneg : 0 ≤ a * ((q : ℤ) - 2) := by
          exact mul_nonneg ha_nonneg hq_sub_two_nonneg
        exact mul_nonneg hmul_nonneg hq_add_one_nonneg
      have hdiff_nonneg :
          0 ≤ π0 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) -
              ((π0 - a) * (q : ℤ) * ((q : ℤ) - 1) + (-a - 1) * ((q : ℤ) - 2)) := by
        rw [hdiff]
        nlinarith
      linarith
    exact hbound1.trans hbound2
  exact_mod_cast hnum_int

/-- Once the split is normalized and one axis vertex is forced onto the
upper branch, the next top vertex lies in the corresponding split hull. -/
private lemma nextTopVertex_mem_normalizedSplitHull
    {q : ℕ}
    (hq : 4 ≤ q)
    {π : Fin 2 → ℤ}
    {π0 : ℤ}
    (horigin :
      origin ∈ split_branch_lower (layer q) π π0)
    (htop_strip :
      topVertex q ∈ split_strip π π0)
    (haxis_upper :
      x0AxisVertex ∈ split_branch_upper (layer q) π π0 ∨
        x1AxisVertex ∈ split_branch_upper (layer q) π π0) :
    topVertex (q ^ 2 - 2) ∈ split_hull (layer q) π π0 := by
  rcases haxis_upper with hx0_upper | hx1_upper
  · -- Use the left bridge point and the upper `(1,0)` vertex to span the next apex.
    have hleft_lower :
        leftBoundaryPoint q ∈ split_branch_lower (layer q) π π0 :=
      leftBoundaryPoint_mem_lower_of_normalized hq horigin htop_strip hx0_upper
    exact mem_split_hull_of_segment
      (Or.inl hleft_lower)
      (Or.inr hx0_upper)
      (nextTopVertex_mem_leftBoundarySegment hq)
  · -- The symmetric branch uses the right bridge point and the upper `(0,1)` vertex.
    have hright_lower :
        rightBoundaryPoint q ∈ split_branch_lower (layer q) π π0 :=
      rightBoundaryPoint_mem_lower_of_normalized hq horigin htop_strip hx1_upper
    exact mem_split_hull_of_segment
      (Or.inl hright_lower)
      (Or.inr hx1_upper)
      (nextTopVertex_mem_rightBoundarySegment hq)

/-- The next top vertex lies on the diagonal segment from the origin to
the current top vertex. -/
private lemma nextTopVertex_mem_originTopSegment
    {q : ℕ}
    (hq : 4 ≤ q) :
    topVertex (q ^ 2 - 2) ∈
      segment ℝ origin (topVertex q) := by
  -- Use the explicit diagonal interpolation parameter and check that it lies in `[0, 1]`.
  rw [segment_eq_image_lineMap]
  refine ⟨((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 2) / ((q : ℝ) * ((q : ℝ) ^ 2 - 3)), ?_, ?_⟩
  · have hq_real : (4 : ℝ) ≤ q := by
      exact_mod_cast hq
    have hq_pos : (0 : ℝ) < q := by
      nlinarith
    have hden_pos : 0 < (q : ℝ) * ((q : ℝ) ^ 2 - 3) := by
      have hquad_pos : 0 < (q : ℝ) ^ 2 - 3 := by
        nlinarith
      positivity
    refine ⟨?_, ?_⟩
    · exact div_nonneg (by nlinarith) hden_pos.le
    · rw [div_le_one hden_pos]
      nlinarith
  · -- Both coordinates collapse to the same scalar identity after clearing denominators.
    ext i
    fin_cases i
    · have hq_real : (4 : ℝ) ≤ q := by
        exact_mod_cast hq
      have hq_ne : (q : ℝ) ≠ 0 := by
        nlinarith
      have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by
        nlinarith
      have hnext_den_ne : ((q : ℝ) ^ 2 - 3) ≠ 0 := by
        nlinarith
      have hsq_lower : 2 ≤ q ^ 2 := by
        have hq_one : 1 ≤ q := by
          omega
        have hq_le_sq : q ≤ q ^ 2 := by
          simpa [pow_two, Nat.mul_comm] using (Nat.mul_le_mul_left q hq_one)
        exact le_trans (by omega) hq_le_sq
      have hcoord :
          topVertex (q ^ 2 - 2) 0 =
            (AffineMap.lineMap
              origin
              (topVertex q)
              (((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 2) / ((q : ℝ) * ((q : ℝ) ^ 2 - 3)))) 0 := by
        have hscalar :
            ((q : ℝ) ^ 2 - 2) / ((q : ℝ) ^ 2 - 3) =
              (((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 2) / ((q : ℝ) * ((q : ℝ) ^ 2 - 3))) *
                ((q : ℝ) / ((q : ℝ) - 1)) := by
          field_simp [hq_ne, hq_sub_ne, hnext_den_ne]
        have htop_den :
            (q : ℝ) ^ 2 - 2 - 1 = (q : ℝ) ^ 2 - 3 := by
          ring
        simpa [AffineMap.lineMap_apply_module, topVertex, origin,
          Nat.cast_sub hsq_lower, htop_den] using hscalar
      simpa using hcoord.symm
    · have hq_real : (4 : ℝ) ≤ q := by
        exact_mod_cast hq
      have hq_ne : (q : ℝ) ≠ 0 := by
        nlinarith
      have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by
        nlinarith
      have hnext_den_ne : ((q : ℝ) ^ 2 - 3) ≠ 0 := by
        nlinarith
      have hsq_lower : 2 ≤ q ^ 2 := by
        have hq_one : 1 ≤ q := by
          omega
        have hq_le_sq : q ≤ q ^ 2 := by
          simpa [pow_two, Nat.mul_comm] using (Nat.mul_le_mul_left q hq_one)
        exact le_trans (by omega) hq_le_sq
      have hcoord :
          topVertex (q ^ 2 - 2) 1 =
            (AffineMap.lineMap
              origin
              (topVertex q)
              (((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 2) / ((q : ℝ) * ((q : ℝ) ^ 2 - 3)))) 1 := by
        have hscalar :
            ((q : ℝ) ^ 2 - 2) / ((q : ℝ) ^ 2 - 3) =
              (((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 2) / ((q : ℝ) * ((q : ℝ) ^ 2 - 3))) *
                ((q : ℝ) / ((q : ℝ) - 1)) := by
          field_simp [hq_ne, hq_sub_ne, hnext_den_ne]
        have htop_den :
            (q : ℝ) ^ 2 - 2 - 1 = (q : ℝ) ^ 2 - 3 := by
          ring
        simpa [AffineMap.lineMap_apply_module, topVertex, origin,
          Nat.cast_sub hsq_lower, htop_den] using hscalar
      simpa using hcoord.symm

/-- In the genuine strip case, one sign normalization suffices to place
the next top vertex into the arbitrary split hull. -/
private lemma nextTopVertex_mem_twoSideSplitHullOfStripCase
    {q : ℕ}
    (hq : 4 ≤ q)
    (s : TwoSideSplit (layer q))
    (htop_strip :
      topVertex q ∈ split_strip s.π s.π0) :
    topVertex (q ^ 2 - 2) ∈
      split_hull (layer q) s.π s.π0 := by
  have hq2 : 2 ≤ q := by
    omega
  have haxes := axisVertices_mem_layer hq2
  by_cases hπ0_nonneg : 0 ≤ s.π0
  · have horigin_lower :
        origin ∈ split_branch_lower (layer q) s.π s.π0 := by
      -- When `π₀ ≥ 0`, the origin lies on the lower side because its split value is `0`.
      refine (mem_split_branch_lower_iff).2 ⟨haxes.1, ?_⟩
      rw [split_dot_origin]
      exact_mod_cast hπ0_nonneg
    have haxis_upper :
        x0AxisVertex ∈ split_branch_upper (layer q) s.π s.π0 ∨
          x1AxisVertex ∈ split_branch_upper (layer q) s.π s.π0 :=
      upperWitness_forces_axisUpper hq horigin_lower htop_strip s.upper_nonempty
    exact nextTopVertex_mem_normalizedSplitHull
      hq horigin_lower htop_strip haxis_upper
  · have horigin_lower_neg :
        origin ∈
          split_branch_lower (layer q) (-s.π) (-s.π0 - 1) := by
      -- Reversing the split puts the origin on the lower branch.
      refine (mem_split_branch_lower_iff).2 ⟨haxes.1, ?_⟩
      rw [split_dot_origin]
      have hπ0_le_neg_one : s.π0 + 1 ≤ 0 := by
        omega
      have hbound_int : (0 : ℤ) ≤ -s.π0 - 1 := by
        omega
      have hbound : (0 : ℝ) ≤ (((-s.π0 - 1 : ℤ) : ℝ)) := by
        exact_mod_cast hbound_int
      simpa using hbound
    have htop_strip_neg :
        topVertex q ∈ split_strip (-s.π) (-s.π0 - 1) := by
      -- Negating the split data preserves strip membership after rewriting both strict bounds.
      rcases (mem_split_strip_iff).1 htop_strip with ⟨htop_lower, htop_upper⟩
      refine (mem_split_strip_iff).2 ?_
      rw [Int.realDotProduct_neg]
      constructor
      · have hcast : (((-s.π0 - 1 : ℤ) : ℝ)) = -((s.π0 : ℝ) + 1) := by
          norm_num
          ring
        have hlower : -((s.π0 : ℝ) + 1) < -Int.realDotProduct s.π (topVertex q) := by
          linarith
        simpa [hcast] using hlower
      · have hcast : (((-s.π0 - 1 : ℤ) : ℝ) + 1) = -(s.π0 : ℝ) := by
          norm_num
        have hupper : -Int.realDotProduct s.π (topVertex q) < -(s.π0 : ℝ) := by
          linarith
        simpa [hcast] using hupper
    have hupper_nonempty_neg :
        Set.Nonempty (split_branch_upper (layer q) (-s.π) (-s.π0 - 1)) :=
      s.reverse.upper_nonempty
    have haxis_upper_neg :
        x0AxisVertex ∈
            split_branch_upper (layer q) (-s.π) (-s.π0 - 1) ∨
          x1AxisVertex ∈
            split_branch_upper (layer q) (-s.π) (-s.π0 - 1) :=
      upperWitness_forces_axisUpper
        hq horigin_lower_neg htop_strip_neg hupper_nonempty_neg
    have hnext_neg :
        topVertex (q ^ 2 - 2) ∈
          split_hull (layer q) (-s.π) (-s.π0 - 1) :=
      nextTopVertex_mem_normalizedSplitHull
        hq horigin_lower_neg htop_strip_neg haxis_upper_neg
    simpa [split_hull_neg_eq] using hnext_neg

/-- The next top vertex belongs to the split hull of every two-sided
split of the current layer. -/
lemma nextTopVertex_mem_twoSideSplitHull
    {q : ℕ}
    (hq : 4 ≤ q)
    (s : TwoSideSplit (layer q)) :
    topVertex (q ^ 2 - 2) ∈
      split_hull (layer q) s.π s.π0 := by
  have hq2 : 2 ≤ q := by
    omega
  have haxes := axisVertices_mem_layer hq2
  have htopLayer : topVertex q ∈ layer q :=
    topVertex_mem_layer hq2
  have hsplit_convex :
      Convex ℝ (split_hull (layer q) s.π s.π0) := by
    simpa [split_hull] using
      (convex_convexHull ℝ
        (split_branch_lower (layer q) s.π s.π0 ∪
          split_branch_upper (layer q) s.π s.π0))
  have horigin_hull :
      origin ∈ split_hull (layer q) s.π s.π0 :=
    integral_split_value_mem_split_hull haxes.1
      (m := 0)
      (by simpa using split_dot_origin s.π)
  by_cases htop_lower :
      topVertex q ∈ split_branch_lower (layer q) s.π s.π0
  · have htop_hull :
        topVertex q ∈ split_hull (layer q) s.π s.π0 := by
      simpa [split_hull] using
        (subset_convexHull ℝ
          (split_branch_lower (layer q) s.π s.π0 ∪
            split_branch_upper (layer q) s.π s.π0)
          (Or.inl htop_lower))
    -- The easy lower-branch case uses convexity along the origin-to-top diagonal segment.
    exact hsplit_convex.segment_subset
      horigin_hull
      htop_hull
      (nextTopVertex_mem_originTopSegment hq)
  · by_cases htop_upper :
        topVertex q ∈ split_branch_upper (layer q) s.π s.π0
    · have htop_hull :
          topVertex q ∈ split_hull (layer q) s.π s.π0 := by
        simpa [split_hull] using
          (subset_convexHull ℝ
            (split_branch_lower (layer q) s.π s.π0 ∪
              split_branch_upper (layer q) s.π s.π0)
            (Or.inr htop_upper))
      -- The upper-branch case is symmetric: the same diagonal segment stays in the split hull.
      exact hsplit_convex.segment_subset
        horigin_hull
        htop_hull
        (nextTopVertex_mem_originTopSegment hq)
    · have htop_strip :
          topVertex q ∈ split_strip s.π s.π0 := by
        -- Outside the lower and upper branches, the current top vertex must lie in the strip.
        refine (mem_split_strip_iff).2 ?_
        have hnot_lower_ineq : ¬ Int.realDotProduct s.π (topVertex q) ≤ (s.π0 : ℝ) := by
          intro hle
          exact htop_lower ((mem_split_branch_lower_iff).2 ⟨htopLayer, hle⟩)
        have hnot_upper_ineq : ¬ (s.π0 : ℝ) + 1 ≤ Int.realDotProduct s.π (topVertex q) := by
          intro hge
          exact htop_upper ((mem_split_branch_upper_iff).2 ⟨htopLayer, hge⟩)
        exact ⟨lt_of_not_ge hnot_lower_ineq, lt_of_not_ge hnot_upper_ineq⟩
      -- The strip case is the only place where the normalized split-hull machinery is needed.
      exact nextTopVertex_mem_twoSideSplitHullOfStripCase hq s htop_strip

/-- The successive layer denominators, starting at `4` and changing from `q` to `q² - 2`
at each step. -/
@[expose] def denominator : ℕ → ℕ
  | 0 => 4
  | n + 1 => denominator n ^ 2 - 2

/-- Every denominator in the recursive layer family stays at least `4`.
-/
lemma denominator_ge_four
    (n : ℕ) :
    4 ≤ denominator n := by
  induction n with
  | zero =>
      simp [denominator]
  | succ n ihn =>
      have hsquare :
          16 ≤ denominator n ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul ihn ihn
      have hnext : 4 ≤ denominator n ^ 2 - 2 := by
        omega
      simpa [denominator] using hnext

/-- The split hull cut out by the left separating split already
satisfies the sharper future left-facet inequality. -/
private lemma mem_leftFutureFacet_of_leftSplitHull
    {q : ℕ}
    (hq : 4 ≤ q)
    {x : Fin 2 → ℝ}
    (hx :
    x ∈ split_hull
        (layer q)
        (![((q : ℤ) - 1), -1] : Fin 2 → ℤ)
        ((q : ℤ) - 2)) :
    x 0 ≤ 1 + x 1 / (q ^ 2 - 2 : ℝ) := by
  have hq_real : (4 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hd_pos : (0 : ℝ) < (q ^ 2 - 2 : ℝ) := by
    nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    nlinarith
  have hq_ne : (q : ℝ) ≠ 0 := by
    linarith
  have hconv :
      Convex ℝ {y : Fin 2 → ℝ | y 0 ≤ 1 + y 1 / (q ^ 2 - 2 : ℝ)} := by
    -- The future left-facet halfspace is convex because the defining inequality is affine.
    intro y hy z hz a b ha hb hab
    have hy' : y 0 ≤ 1 + y 1 / (q ^ 2 - 2 : ℝ) := by
      simpa using hy
    have hz' : z 0 ≤ 1 + z 1 / (q ^ 2 - 2 : ℝ) := by
      simpa using hz
    have hscaledy : a * y 0 ≤ a * (1 + y 1 / (q ^ 2 - 2 : ℝ)) := by
      gcongr
    have hscaledz : b * z 0 ≤ b * (1 + z 1 / (q ^ 2 - 2 : ℝ)) := by
      gcongr
    have hsum :
        a * y 0 + b * z 0 ≤
          a * (1 + y 1 / (q ^ 2 - 2 : ℝ)) + b * (1 + z 1 / (q ^ 2 - 2 : ℝ)) := by
      linarith
    have hrewrite :
        a * (1 + y 1 / (q ^ 2 - 2 : ℝ)) + b * (1 + z 1 / (q ^ 2 - 2 : ℝ)) =
          1 + (a * y 1 + b * z 1) / (q ^ 2 - 2 : ℝ) := by
      calc
        a * (1 + y 1 / (q ^ 2 - 2 : ℝ)) + b * (1 + z 1 / (q ^ 2 - 2 : ℝ))
            = a + b + (a * y 1 + b * z 1) / (q ^ 2 - 2 : ℝ) := by ring
        _ = 1 + (a * y 1 + b * z 1) / (q ^ 2 - 2 : ℝ) := by rw [hab]
    simpa only [Set.mem_ofPred_eq, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hsum.trans_eq hrewrite
  rw [split_hull] at hx
  refine (convexHull_min ?_ hconv) hx
  intro y hy
  rcases hy with hyLower | hyUpper
  · rcases (mem_split_branch_lower_iff).1 hyLower with ⟨hyLayer, hyLowerIneq⟩
    rcases (mem_layer_iff).1 hyLayer with
      ⟨hy0, hy1, hyUpperFacet, hyRightFacet⟩
    have hyLowerExplicit : ((q : ℝ) - 1) * y 0 - y 1 ≤ (q : ℝ) - 2 := by
      -- Expand the left split functional so the branch inequality becomes a scalar inequality.
      simpa [Int.realDotProduct_eq_sum, Fin.sum_univ_two, Int.cast_sub, sub_eq_add_neg,
        add_assoc, add_left_comm, add_comm]
        using hyLowerIneq
    have hscaled : (q ^ 2 - 2 : ℝ) * y 0 ≤ (q ^ 2 - 2 : ℝ) + y 1 := by
      -- Combine the lower-branch inequality with the current upper slanted facet.
      have hyUpperScaled : (q : ℝ) * y 1 - y 0 ≤ (q : ℝ) := by
        have hyMul :
            (q : ℝ) * y 1 ≤ (q : ℝ) * (1 + y 0 / (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hyUpperFacet hq_pos.le
        have hyMul' : (q : ℝ) * y 1 ≤ (q : ℝ) + y 0 := by
          calc
            (q : ℝ) * y 1 ≤ (q : ℝ) * (1 + y 0 / (q : ℝ)) := hyMul
            _ = (q : ℝ) + y 0 := by
              field_simp [hq_ne]
        linarith
      nlinarith [hyLowerExplicit, hyUpperScaled]
    have hratio :
        y 0 ≤ ((q ^ 2 - 2 : ℝ) + y 1) / (q ^ 2 - 2 : ℝ) := by
      exact (le_div_iff₀ hd_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
    have hrewrite :
        ((q ^ 2 - 2 : ℝ) + y 1) / (q ^ 2 - 2 : ℝ) =
          1 + y 1 / (q ^ 2 - 2 : ℝ) := by
      field_simp [show (q ^ 2 - 2 : ℝ) ≠ 0 by linarith]
    simpa [hrewrite] using hratio
  · rcases (mem_split_branch_upper_iff).1 hyUpper with ⟨hyLayer, hyUpperIneq⟩
    rcases (mem_layer_iff).1 hyLayer with
      ⟨hy0, hy1, hyUpperFacet, hyRightFacet⟩
    have hyUpperExplicit : (q : ℝ) - 1 ≤ ((q : ℝ) - 1) * y 0 - y 1 := by
      -- The upper branch of the left separating split has the complementary scalar form.
      have hyUpperExpanded : (q : ℝ) + (1 + (-2 + y 1)) ≤ ((q : ℝ) + -1) * y 0 := by
        simpa [Int.realDotProduct_eq_sum, Fin.sum_univ_two, Int.cast_sub, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm]
          using hyUpperIneq
      nlinarith
    have hscaled : (q ^ 2 - 2 : ℝ) * y 0 ≤ (q ^ 2 - 2 : ℝ) + y 1 := by
      -- Combine the upper-branch inequality with the current right slanted facet.
      have hyRightScaled : (q : ℝ) * y 0 - y 1 ≤ (q : ℝ) := by
        have hyMul :
            (q : ℝ) * y 0 ≤ (q : ℝ) * (1 + y 1 / (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hyRightFacet hq_pos.le
        have hyMul' : (q : ℝ) * y 0 ≤ (q : ℝ) + y 1 := by
          calc
            (q : ℝ) * y 0 ≤ (q : ℝ) * (1 + y 1 / (q : ℝ)) := hyMul
            _ = (q : ℝ) + y 1 := by
              field_simp [hq_ne]
        linarith
      nlinarith [hyUpperExplicit, hyRightScaled, hq_real]
    have hratio :
        y 0 ≤ ((q ^ 2 - 2 : ℝ) + y 1) / (q ^ 2 - 2 : ℝ) := by
      exact (le_div_iff₀ hd_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
    have hrewrite :
        ((q ^ 2 - 2 : ℝ) + y 1) / (q ^ 2 - 2 : ℝ) =
          1 + y 1 / (q ^ 2 - 2 : ℝ) := by
      field_simp [show (q ^ 2 - 2 : ℝ) ≠ 0 by linarith]
    simpa [hrewrite] using hratio

/-- The split hull cut out by the right separating split already
satisfies the sharper future upper-facet inequality. -/
private lemma mem_rightFutureFacet_of_rightSplitHull
    {q : ℕ}
    (hq : 4 ≤ q)
    {x : Fin 2 → ℝ}
    (hx :
    x ∈ split_hull
        (layer q)
        (![-1, ((q : ℤ) - 1)] : Fin 2 → ℤ)
        ((q : ℤ) - 2)) :
    x 1 ≤ 1 + x 0 / (q ^ 2 - 2 : ℝ) := by
  have hq_real : (4 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hd_pos : (0 : ℝ) < (q ^ 2 - 2 : ℝ) := by
    nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    nlinarith
  have hq_ne : (q : ℝ) ≠ 0 := by
    linarith
  have hconv :
      Convex ℝ {y : Fin 2 → ℝ | y 1 ≤ 1 + y 0 / (q ^ 2 - 2 : ℝ)} := by
    -- The future upper-facet halfspace is convex for the same affine reason.
    intro y hy z hz a b ha hb hab
    have hy' : y 1 ≤ 1 + y 0 / (q ^ 2 - 2 : ℝ) := by
      simpa using hy
    have hz' : z 1 ≤ 1 + z 0 / (q ^ 2 - 2 : ℝ) := by
      simpa using hz
    have hscaledy : a * y 1 ≤ a * (1 + y 0 / (q ^ 2 - 2 : ℝ)) := by
      gcongr
    have hscaledz : b * z 1 ≤ b * (1 + z 0 / (q ^ 2 - 2 : ℝ)) := by
      gcongr
    have hsum :
        a * y 1 + b * z 1 ≤
          a * (1 + y 0 / (q ^ 2 - 2 : ℝ)) + b * (1 + z 0 / (q ^ 2 - 2 : ℝ)) := by
      linarith
    have hrewrite :
        a * (1 + y 0 / (q ^ 2 - 2 : ℝ)) + b * (1 + z 0 / (q ^ 2 - 2 : ℝ)) =
          1 + (a * y 0 + b * z 0) / (q ^ 2 - 2 : ℝ) := by
      calc
        a * (1 + y 0 / (q ^ 2 - 2 : ℝ)) + b * (1 + z 0 / (q ^ 2 - 2 : ℝ))
            = a + b + (a * y 0 + b * z 0) / (q ^ 2 - 2 : ℝ) := by ring
        _ = 1 + (a * y 0 + b * z 0) / (q ^ 2 - 2 : ℝ) := by rw [hab]
    simpa only [Set.mem_ofPred_eq, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hsum.trans_eq hrewrite
  rw [split_hull] at hx
  refine (convexHull_min ?_ hconv) hx
  intro y hy
  rcases hy with hyLower | hyUpper
  · rcases (mem_split_branch_lower_iff).1 hyLower with ⟨hyLayer, hyLowerIneq⟩
    rcases (mem_layer_iff).1 hyLayer with
      ⟨hy0, hy1, hyUpperFacet, hyRightFacet⟩
    have hyLowerExplicit : -y 0 + ((q : ℝ) - 1) * y 1 ≤ (q : ℝ) - 2 := by
      -- Expand the right split functional on the lower branch.
      simpa [Int.realDotProduct_eq_sum, Fin.sum_univ_two, Int.cast_sub, sub_eq_add_neg,
        add_assoc, add_left_comm, add_comm]
        using hyLowerIneq
    have hscaled : (q ^ 2 - 2 : ℝ) * y 1 ≤ (q ^ 2 - 2 : ℝ) + y 0 := by
      -- Combine the lower branch with the current right slanted facet.
      have hyRightScaled : (q : ℝ) * y 0 - y 1 ≤ (q : ℝ) := by
        have hyMul :
            (q : ℝ) * y 0 ≤ (q : ℝ) * (1 + y 1 / (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hyRightFacet hq_pos.le
        have hyMul' : (q : ℝ) * y 0 ≤ (q : ℝ) + y 1 := by
          calc
            (q : ℝ) * y 0 ≤ (q : ℝ) * (1 + y 1 / (q : ℝ)) := hyMul
            _ = (q : ℝ) + y 1 := by
              field_simp [hq_ne]
        linarith
      nlinarith [hyLowerExplicit, hyRightScaled]
    have hratio :
        y 1 ≤ ((q ^ 2 - 2 : ℝ) + y 0) / (q ^ 2 - 2 : ℝ) := by
      exact (le_div_iff₀ hd_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
    have hrewrite :
        ((q ^ 2 - 2 : ℝ) + y 0) / (q ^ 2 - 2 : ℝ) =
          1 + y 0 / (q ^ 2 - 2 : ℝ) := by
      field_simp [show (q ^ 2 - 2 : ℝ) ≠ 0 by linarith]
    simpa [hrewrite] using hratio
  · rcases (mem_split_branch_upper_iff).1 hyUpper with ⟨hyLayer, hyUpperIneq⟩
    rcases (mem_layer_iff).1 hyLayer with
      ⟨hy0, hy1, hyUpperFacet, hyRightFacet⟩
    have hyUpperExplicit : (q : ℝ) - 1 ≤ -y 0 + ((q : ℝ) - 1) * y 1 := by
      -- The upper branch again becomes an explicit scalar inequality after expansion.
      have hyUpperExpanded : (q : ℝ) + (1 + (-2 + y 0)) ≤ ((q : ℝ) + -1) * y 1 := by
        simpa [Int.realDotProduct_eq_sum, Fin.sum_univ_two, Int.cast_sub, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm]
          using hyUpperIneq
      nlinarith
    have hscaled : (q ^ 2 - 2 : ℝ) * y 1 ≤ (q ^ 2 - 2 : ℝ) + y 0 := by
      -- Combine the upper branch with the current upper slanted facet.
      have hyUpperScaled : (q : ℝ) * y 1 - y 0 ≤ (q : ℝ) := by
        have hyMul :
            (q : ℝ) * y 1 ≤ (q : ℝ) * (1 + y 0 / (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hyUpperFacet hq_pos.le
        have hyMul' : (q : ℝ) * y 1 ≤ (q : ℝ) + y 0 := by
          calc
            (q : ℝ) * y 1 ≤ (q : ℝ) * (1 + y 0 / (q : ℝ)) := hyMul
            _ = (q : ℝ) + y 0 := by
              field_simp [hq_ne]
        linarith
      nlinarith [hyUpperExplicit, hyUpperScaled, hq_real]
    have hratio :
        y 1 ≤ ((q ^ 2 - 2 : ℝ) + y 0) / (q ^ 2 - 2 : ℝ) := by
      exact (le_div_iff₀ hd_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
    have hrewrite :
        ((q ^ 2 - 2 : ℝ) + y 0) / (q ^ 2 - 2 : ℝ) =
          1 + y 0 / (q ^ 2 - 2 : ℝ) := by
      field_simp [show (q ^ 2 - 2 : ℝ) ≠ 0 by linarith]
    simpa [hrewrite] using hratio

/-- The two explicit facet-separating two-sided splits force every
point of the closure into the next layer. -/
private lemma twoSideSplitClosure_subset_nextLayer
    {q : ℕ}
    (hq : 4 ≤ q) :
    two_side_split_closure (layer q) ⊆
      layer (q ^ 2 - 2) := by
  intro x hx
  rcases (mem_two_side_split_closure_iff _ x).1 hx with ⟨hxLayer, hxSplitHull⟩
  have hq2 : 2 ≤ q := by
    omega
  have haxes := axisVertices_mem_layer hq2
  rcases (mem_layer_iff).1 hxLayer with ⟨hx0, hx1, hxUpperFacet, hxRightFacet⟩
  let leftSplit : TwoSideSplit (layer q) :=
    { π := ![((q : ℤ) - 1), -1]
      π0 := (q : ℤ) - 2
      nonzero := by
        -- The second coefficient is `-1`, so this separating split is genuinely nonzero.
        intro hzero
        have hzeroAtOne := congrFun hzero 1
        norm_num at hzeroAtOne
      lower_nonempty := by
        -- The origin witnesses that the lower branch is nonempty.
        refine ⟨origin, ?_⟩
        refine (mem_split_branch_lower_iff).2 ⟨haxes.1, ?_⟩
        rw [split_dot_origin]
        have hbound : (0 : ℝ) ≤ (q : ℝ) - 2 := by
          have hq_real : (4 : ℝ) ≤ q := by
            exact_mod_cast hq
          linarith
        simpa using hbound
      upper_nonempty := by
        -- The axis vertex `(1,0)` witnesses that the upper branch is nonempty.
        refine ⟨x0AxisVertex, ?_⟩
        refine (mem_split_branch_upper_iff).2 ⟨haxes.2.1, ?_⟩
        rw [split_dot_x0AxisVertex]
        have hcast :
            (q : ℝ) - 2 + 1 = (q : ℝ) - 1 := by
          ring
        simpa using (le_of_eq hcast) }
  let rightSplit : TwoSideSplit (layer q) :=
    { π := ![-1, ((q : ℤ) - 1)]
      π0 := (q : ℤ) - 2
      nonzero := by
        -- The first coefficient is `-1`, so the symmetric separating split is nonzero.
        intro hzero
        have hzeroAtZero := congrFun hzero 0
        norm_num at hzeroAtZero
      lower_nonempty := by
        -- The origin also lies on the lower side of the symmetric split.
        refine ⟨origin, ?_⟩
        refine (mem_split_branch_lower_iff).2 ⟨haxes.1, ?_⟩
        rw [split_dot_origin]
        have hbound : (0 : ℝ) ≤ (q : ℝ) - 2 := by
          have hq_real : (4 : ℝ) ≤ q := by
            exact_mod_cast hq
          linarith
        simpa using hbound
      upper_nonempty := by
        -- The axis vertex `(0,1)` provides the upper witness on the symmetric side.
        refine ⟨x1AxisVertex, ?_⟩
        refine (mem_split_branch_upper_iff).2 ⟨haxes.2.2, ?_⟩
        rw [split_dot_x1AxisVertex]
        have hcast :
            (q : ℝ) - 2 + 1 = (q : ℝ) - 1 := by
          ring
        simpa using (le_of_eq hcast) }
  refine (mem_layer_iff).2 ⟨hx0, hx1, ?_, ?_⟩
  · -- Apply the right separating split to recover the sharper upper slanted facet.
    have hxRightHull :
        x ∈ split_hull
          (layer q)
          (![-1, ((q : ℤ) - 1)] : Fin 2 → ℤ)
          ((q : ℤ) - 2) := by
      simpa [rightSplit] using hxSplitHull rightSplit
    have hsq_lower : 2 ≤ q ^ 2 := by
      have hq_one : 1 ≤ q := by
        omega
      have hq_le_sq : q ≤ q ^ 2 := by
        simpa [pow_two, Nat.mul_comm] using (Nat.mul_le_mul_left q hq_one)
      exact le_trans (by omega) hq_le_sq
    simpa [Nat.cast_sub hsq_lower] using
      mem_rightFutureFacet_of_rightSplitHull hq hxRightHull
  · -- Apply the left separating split to recover the sharper left slanted facet.
    have hxLeftHull :
        x ∈ split_hull
          (layer q)
          (![((q : ℤ) - 1), -1] : Fin 2 → ℤ)
          ((q : ℤ) - 2) := by
      simpa [leftSplit] using hxSplitHull leftSplit
    have hsq_lower : 2 ≤ q ^ 2 := by
      have hq_one : 1 ≤ q := by
        omega
      have hq_le_sq : q ≤ q ^ 2 := by
        simpa [pow_two, Nat.mul_comm] using (Nat.mul_le_mul_left q hq_one)
      exact le_trans (by omega) hq_le_sq
    simpa [Nat.cast_sub hsq_lower] using
      mem_leftFutureFacet_of_leftSplitHull hq hxLeftHull

/-- Every point of the next layer belongs to the two-side-split closure of the
current layer. -/
private lemma nextLayer_subset_twoSideSplitClosure
    {q : ℕ}
    (hq : 4 ≤ q) :
    layer (q ^ 2 - 2) ⊆
      two_side_split_closure (layer q) := by
  have hq2 : 2 ≤ q := by
    omega
  have hq_le_next : q ≤ q ^ 2 - 2 := by
    have hq_int : (4 : ℤ) ≤ q := by
      exact_mod_cast hq
    have hq_plus_two_le_sq_int : (q : ℤ) + 2 ≤ q ^ 2 := by
      nlinarith
    have hq_plus_two_le_sq : q + 2 ≤ q ^ 2 := by
      exact_mod_cast hq_plus_two_le_sq_int
    omega
  have hnext2 : 2 ≤ q ^ 2 - 2 := by
    omega
  have haxes := axisVertices_mem_layer hq2
  intro x hx
  rw [mem_two_side_split_closure_iff]
  have hxLayer :
      x ∈ layer q := by
    -- The next layer sits inside the current layer because the slanted facets only get weaker.
    rcases (mem_layer_iff).1 hx with ⟨hx0, hx1, hxUpper, hxRight⟩
    have hq_ne : (q : ℝ) ≠ 0 := by
      have hq_pos : (0 : ℝ) < q := by
        exact_mod_cast (show 0 < q by omega)
      linarith
    have hnext_ne : (((q ^ 2 - 2 : ℕ) : ℝ)) ≠ 0 := by
      have hnext_pos : (0 : ℝ) < ((q ^ 2 - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < q ^ 2 - 2 by omega)
      linarith
    have hq_le_next_real : (q : ℝ) ≤ ((q ^ 2 - 2 : ℕ) : ℝ) := by
      exact_mod_cast hq_le_next
    refine (mem_layer_iff).2 ⟨hx0, hx1, ?_, ?_⟩
    · have hfrac :
          x 0 / ((q ^ 2 - 2 : ℕ) : ℝ) ≤ x 0 / (q : ℝ) := by
        field_simp [hq_ne, hnext_ne]
        nlinarith [hx0, hq_le_next_real]
      linarith
    · have hfrac :
          x 1 / ((q ^ 2 - 2 : ℕ) : ℝ) ≤ x 1 / (q : ℝ) := by
        field_simp [hq_ne, hnext_ne]
        nlinarith [hx1, hq_le_next_real]
      linarith
  refine ⟨hxLayer, ?_⟩
  intro s
  have hsplit_convex :
      Convex ℝ (split_hull (layer q) s.π s.π0) := by
    simpa [split_hull] using
      (convex_convexHull ℝ
        (split_branch_lower (layer q) s.π s.π0 ∪
          split_branch_upper (layer q) s.π s.π0))
  have horigin_hull :
      origin ∈ split_hull (layer q) s.π s.π0 :=
    integral_split_value_mem_split_hull haxes.1
      (m := 0)
      (by simpa using split_dot_origin s.π)
  have hx0_hull :
      x0AxisVertex ∈ split_hull (layer q) s.π s.π0 :=
    integral_split_value_mem_split_hull haxes.2.1
      (m := s.π 0)
      (by rw [split_dot_x0AxisVertex])
  have hx1_hull :
      x1AxisVertex ∈ split_hull (layer q) s.π s.π0 :=
    integral_split_value_mem_split_hull haxes.2.2
      (m := s.π 1)
      (by rw [split_dot_x1AxisVertex])
  have hnext_hull :
      topVertex (q ^ 2 - 2) ∈ split_hull (layer q) s.π s.π0 :=
    nextTopVertex_mem_twoSideSplitHull hq s
  rcases layer_subset_triangleUnion hnext2 hx with hxTri | hxTri
  · -- Push the left triangle generators into the ambient split hull, then use convexity.
    refine convexHull_min ?_ hsplit_convex hxTri
    rintro y ⟨i, rfl⟩
    fin_cases i
    · exact horigin_hull
    · exact hx0_hull
    · exact hnext_hull
  · -- The symmetric triangle uses the other axis vertex instead.
    refine convexHull_min ?_ hsplit_convex hxTri
    rintro y ⟨i, rfl⟩
    fin_cases i
    · exact horigin_hull
    · exact hx1_hull
    · exact hnext_hull

/-- For `q ≥ 4`, one two-side-split closure step sends the layer with denominator `q` to
the layer with denominator `q² - 2`. -/
lemma twoSideSplitClosure_layer_eq
    {q : ℕ}
    (hq : 4 ≤ q) :
    two_side_split_closure (layer q) =
      layer (q ^ 2 - 2) := by
  exact Set.Subset.antisymm
    (twoSideSplitClosure_subset_nextLayer hq)
    (nextLayer_subset_twoSideSplitClosure hq)

/-- After `k` two-side-split iterations, the quadrilateral is the
layer with denominator `denominator k`. -/
lemma iterate_eq_layer
    (k : ℕ) :
    (two_side_split_closure^[k]) polyhedron =
      layer (denominator k) := by
  induction k with
  | zero =>
      -- The base layer is the initial quadrilateral.
      simp [denominator, polyhedron_eq_layer]
  | succ k ih =>
      -- Each additional iterate applies the exact one-step layer recursion.
      rw [Function.iterate_succ_apply', ih]
      rw [twoSideSplitClosure_layer_eq (denominator_ge_four k)]
      simp [denominator]

/-- For the quadrilateral in the nonnegative quadrant with slanted facets
`x₂ ≤ 1 + x₁ / 4` and `x₁ ≤ 1 + x₂ / 4`, no positive finite iterate of the two-side-split
closure equals its pure-integer hull. -/
theorem iterate_ne_integerHull
    (k : ℕ)
    (hk : 1 ≤ k) :
    (two_side_split_closure^[k]) polyhedron ≠
      IntegerHull.hull polyhedron := by
  -- The top vertex of the iterated layer survives and is separated from the integer hull.
  have _hk_pos : 0 < k := by omega
  intro hEq
  have hk' : 2 ≤ denominator k := by
    have hfour : 4 ≤ denominator k :=
      denominator_ge_four k
    omega
  have htop_mem :
      topVertex (denominator k) ∈
        (two_side_split_closure^[k]) polyhedron := by
    -- The iterate formula reduces membership to the explicit layer inequalities.
    rw [iterate_eq_layer]
    exact topVertex_mem_layer hk'
  have htop_hull :
      topVertex (denominator k) ∈
        IntegerHull.hull polyhedron := by
    simpa [hEq] using htop_mem
  have htop_le_one :
      topVertex (denominator k) 0 ≤ 1 :=
    hull_subset_first_le_one htop_hull
  have htop_gt_one :
      1 < topVertex (denominator k) 0 :=
    one_lt_topVertex_first hk'
  linarith

/-- No positive finite iterate of the two-side-split closure of the quadrilateral `P` equals
`conv(S)`, where `S = P ∩ ℤ²`. -/
theorem iterate_ne_convexHull_integerSet
    (k : ℕ)
    (hk : 1 ≤ k) :
    (two_side_split_closure^[k]) polyhedron ≠
      convexHull ℝ integerSet := by
  -- Express the convex hull of the lattice intersection as the pure-integer hull.
  simpa [hull_eq_convexHull_integerSet] using
    iterate_ne_integerHull k hk

end SymmetricSplitQuadrilateral

end
