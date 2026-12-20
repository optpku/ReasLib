/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Triangle
public import ReasLib.Optimization.IntegerProgramming.IntegerAffine
public import ReasLib.Optimization.IntegerProgramming.IntegerSegment
public import ReasLib.Optimization.IntegerProgramming.LatticeFree.Maximal
public import ReasLib.Optimization.IntegerProgramming.LatticeTriangle
import ReasLib.NumberTheory.CoefficientGcd
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of maximal lattice-free triangles

A maximal lattice-free triangle in the plane falls into three cases.
It has integral vertices and one lattice point in the relative interior
of each edge, or it has a nonintegral vertex whose opposite edge has
at least two relative interior lattice points, or it contains exactly
three lattice points with one in the relative interior of each edge.

In the integral-vertex case, an integer translation and a unimodular
integer matrix take the triangle to the convex hull of `(0, 0)`,
`(2, 0)`, and `(0, 2)`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.5.
-/

public section

open scoped BigOperators IntegerVectorNotation

/-- `has_integral_triangle_vertices T` means that `T` is a triangle whose three vertices are
integral lattice points. -/
@[expose] def has_integral_triangle_vertices (T : Set (Fin 2 → ℝ)) : Prop :=
  ∃ t : Affine.Triangle ℝ (Fin 2 → ℝ), has_triangle_vertices T t ∧ ∀ i : Fin 3, t.points i ∈ ℤ^2

/-- The relative interior of the facet `F` contains exactly one embedded integer point. -/
@[expose] def facet_has_unique_integer_point_in_intrinsicInterior (F : Set (Fin 2 → ℝ)) : Prop :=
  ∃! x : Fin 2 → ℝ, x ∈ intrinsicInterior ℝ F ∧ x ∈ ℤ^2

/-- The relative interior of the facet `F` contains at least two distinct embedded integer
points. -/
@[expose] def facet_has_two_distinct_integer_points_in_intrinsicInterior (F : Set (Fin 2 → ℝ)) : Prop :=
  ∃ x y : Fin 2 → ℝ, x ≠ y ∧ x ∈ intrinsicInterior ℝ F ∩ ℤ^2 ∧ y ∈ intrinsicInterior ℝ F ∩ ℤ^2

/-- Every facet of `T` contains a unique embedded integer point in its relative interior. -/
@[expose] def facets_have_unique_integer_point_in_intrinsicInterior (T : Set (Fin 2 → ℝ)) : Prop :=
  ∀ F : Set (Fin 2 → ℝ), IsFacetOf T F → facet_has_unique_integer_point_in_intrinsicInterior F

/-- Each opposite edge of a realized maximal lattice-free triangle has a lattice point in its
relative interior. -/
lemma triangleFacetLatticeWitnesses
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T) :
    ∃ z : Fin 3 → (Fin 2 → ℝ),
      ∀ i : Fin 3,
        z i ∈ intrinsicInterior ℝ (triangle_opposite_facet t i) ∧ z i ∈ ℤ^2 := by
  classical
  -- Maximality supplies a relative-interior lattice witness on every facet.
  have hfull : affineSpan ℝ T = ⊤ :=
    triangleAffineSpan_eq_top_of_has_triangle_vertices ht
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp hT_maximal
    with ⟨_, _, hfacetWitness⟩
  refine ⟨fun i ↦ Int.cast ∘
      Classical.choose (hfacetWitness (triangle_opposite_facet t i)
        (triangleOppositeFacet_isFacetOf ht i)), ?_⟩
  intro i
  constructor
  · -- The chosen witness lies in the intrinsic interior of the corresponding opposite edge.
    exact Classical.choose_spec (hfacetWitness (triangle_opposite_facet t i)
      (triangleOppositeFacet_isFacetOf ht i))
  · -- Repackage the chosen integer vector as membership in the embedded lattice `ℤ²`.
    exact (mem_integerVectors_iff).2 ⟨Classical.choose
      (hfacetWitness (triangle_opposite_facet t i) (triangleOppositeFacet_isFacetOf ht i)), rfl⟩

/-- Every facet of a maximal
lattice-free realized triangle is one of its three explicit opposite edges. -/
lemma triangleFacet_eq_oppositeFacet
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T)
    {F : Set (Fin 2 → ℝ)}
    (hF : IsFacetOf T F) :
    ∃ i : Fin 3, F = triangle_opposite_facet t i := by
  classical
  have hfull : affineSpan ℝ T = ⊤ :=
    triangleAffineSpan_eq_top_of_has_triangle_vertices ht
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp hT_maximal
    with ⟨hpoly, hfree, hfacetWitness⟩
  let z : Fin 2 → ℤ := Classical.choose (hfacetWitness F hF)
  let x : Fin 2 → ℝ := Int.cast ∘ z
  have hxF : x ∈ intrinsicInterior ℝ F := by
    simpa [x, z] using Classical.choose_spec (hfacetWitness F hF)
  have hxInt : x ∈ ℤ^2 := (mem_integerVectors_iff).2 ⟨z, rfl⟩
  have hxT : x ∈ T := hF.2.1.subset (intrinsicInterior_subset hxF)
  have hx_not_interior : x ∉ t.interior := by
    intro hx
    have hx' : x ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      exact hx
    exact hfree.not_mem_interior hxInt hx'
  have hx_not_vertex : ∀ k : Fin 3, x ≠ t.points k := by
    intro k hxk
    let j0 : Fin 3 := Fin.succAbove k 0
    let j1 : Fin 3 := Fin.succAbove k 1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hj_ne : j0 ≠ j1 := by
      intro hj
      exact h01 (Fin.succAbove_right_injective hj)
    have hk0 : k ≠ j0 := Fin.ne_succAbove k 0
    have hk1 : k ≠ j1 := Fin.ne_succAbove k 1
    have hxj0 : x ∈ triangle_opposite_facet t j0 := by
      rw [hxk]
      simpa [triangle_opposite_facet] using
        (t.point_mem_closedInterior_faceOpposite_iff (i := j0) (j := k)).2 hk0
    have hxj1 : x ∈ triangle_opposite_facet t j1 := by
      rw [hxk]
      simpa [triangle_opposite_facet] using
        (t.point_mem_closedInterior_faceOpposite_iff (i := j1) (j := k)).2 hk1
    have hsubset0 : F ⊆ triangle_opposite_facet t j0 :=
      subset_extreme_of_intrinsicInterior_mem hF.2.1.subset hxF
        (triangleOppositeFacet_isFacetOf ht j0).2.1.isExtreme hxj0
    have hsubset1 : F ⊆ triangle_opposite_facet t j1 :=
      subset_extreme_of_intrinsicInterior_mem hF.2.1.subset hxF
        (triangleOppositeFacet_isFacetOf ht j1).2.1.isExtreme hxj1
    have hEq0 : F = triangle_opposite_facet t j0 :=
      isFacetOf_eq_of_subset_of_is_polyhedron hpoly hF
        (triangleOppositeFacet_isFacetOf ht j0) hsubset0
    have hEq1 : F = triangle_opposite_facet t j1 :=
      isFacetOf_eq_of_subset_of_is_polyhedron hpoly hF
        (triangleOppositeFacet_isFacetOf ht j1) hsubset1
    apply hj_ne
    apply triangleOppositeFacet_injective t
    exact hEq0.symm.trans hEq1
  rcases boundaryPoint_mem_someTriangleOppositeFacet ht hxT hx_not_interior with ⟨i, hxi⟩
  have hsubset : F ⊆ triangle_opposite_facet t i :=
    subset_extreme_of_intrinsicInterior_mem hF.2.1.subset hxF
      (triangleOppositeFacet_isFacetOf ht i).2.1.isExtreme hxi
  exact ⟨i, isFacetOf_eq_of_subset_of_is_polyhedron hpoly hF
    (triangleOppositeFacet_isFacetOf ht i) hsubset⟩

namespace LatticeFreeTriangle

/-- The triangle has integral vertices and each facet contains exactly one embedded
integer point in its relative interior. -/
@[expose] def integralVerticesAndUniqueFacetPoints (T : Set (Fin 2 → ℝ)) : Prop :=
  has_integral_triangle_vertices T ∧
    facets_have_unique_integer_point_in_intrinsicInterior T

/-- Some vertex of the triangle is nonintegral and the opposite facet is a facet of `T`
whose relative interior contains at least two distinct embedded integer points. -/
@[expose] def nonintegralVertexWithTwoOppositePoints (T : Set (Fin 2 → ℝ)) : Prop :=
  ∃ t : Affine.Triangle ℝ (Fin 2 → ℝ),
    has_triangle_vertices T t ∧
      ∃ i : Fin 3,
        t.points i ∉ ℤ^2 ∧
          IsFacetOf T (triangle_opposite_facet t i) ∧
            facet_has_two_distinct_integer_points_in_intrinsicInterior
              (triangle_opposite_facet t i)

/-- The triangle contains exactly three embedded integer points, and each facet contains
exactly one of them in its relative interior. -/
@[expose] def threeLatticePointsAndUniqueFacetPoints (T : Set (Fin 2 → ℝ)) : Prop :=
  (T ∩ ℤ^2).encard = 3 ∧
    facets_have_unique_integer_point_in_intrinsicInterior T

/-- Adding points on the two edges
from a common vertex and subtracting that vertex lands in the triangle interior when the two edge
parameters have sum less than one. -/
private lemma triangle_edgePair_add_sub_mem_interior
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    AffineMap.lineMap (t.points 0) (t.points 1) r +
        AffineMap.lineMap (t.points 0) (t.points 2) s - t.points 0 ∈ t.interior := by
  let w : Fin 3 → ℝ := ![1 - r - s, r, s]
  have hsum : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_three]
    ring
  have hpos : ∀ i, 0 < w i := by
    intro i
    fin_cases i <;> simp [w] <;> linarith
  have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
  have heq :
      Finset.univ.affineCombination ℝ t.points w =
        AffineMap.lineMap (t.points 0) (t.points 1) r +
          AffineMap.lineMap (t.points 0) (t.points 2) s - t.points 0 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    ext k
    simp [w, Fin.sum_univ_three, AffineMap.lineMap_apply_module]
    ring
  rwa [heq] at hmem

/-- Adding points on the edges from vertex 1 and subtracting vertex 1 yields an interior point
when both edge parameters are positive and their sum is less than one. -/
private lemma triangle_edgePairAtOne_add_sub_mem_interior
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    AffineMap.lineMap (t.points 1) (t.points 2) r +
        AffineMap.lineMap (t.points 1) (t.points 0) s - t.points 1 ∈ t.interior := by
  let w : Fin 3 → ℝ := ![s, 1 - r - s, r]
  have hsum : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_three]
  have hpos : ∀ i, 0 < w i := by
    intro i
    fin_cases i <;> simp [w] <;> linarith
  have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
  have heq :
      Finset.univ.affineCombination ℝ t.points w =
        AffineMap.lineMap (t.points 1) (t.points 2) r +
          AffineMap.lineMap (t.points 1) (t.points 0) s - t.points 1 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    ext k
    simp [w, Fin.sum_univ_three, AffineMap.lineMap_apply_module]
    ring
  rwa [heq] at hmem

/-- Adding points with positive parameters on the edges from vertex 0 to vertices 2 and 1 and
subtracting vertex 0 yields an interior point when the parameters sum to less than one. -/
private lemma triangle_edgePairAtZero_swap_add_sub_mem_interior
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    AffineMap.lineMap (t.points 0) (t.points 2) r +
        AffineMap.lineMap (t.points 0) (t.points 1) s - t.points 0 ∈ t.interior := by
  -- Commute the two edge points and apply the vertex-`0` construction.
  simpa [add_comm] using triangle_edgePair_add_sub_mem_interior t hs hr (by linarith)

/-- In a maximal lattice-free triangle with integral vertices, each facet has exactly one lattice
point in its relative interior. -/
private lemma integralVertices_force_caseA
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T)
    (hverts : ∀ i : Fin 3, t.points i ∈ ℤ^2) :
    integralVerticesAndUniqueFacetPoints T := by
  classical
  refine ⟨⟨t, ht, hverts⟩, ?_⟩
  rcases triangleFacetLatticeWitnesses ht hT_maximal with ⟨z, hz⟩
  intro F hF
  rcases triangleFacet_eq_oppositeFacet ht hT_maximal hF with ⟨i, rfl⟩
  refine ⟨z i, hz i, ?_⟩
  intro y hy
  by_contra hyz
  have hfull : affineSpan ℝ T = ⊤ :=
    triangleAffineSpan_eq_top_of_has_triangle_vertices ht
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp
        hT_maximal with
    ⟨_, hfree, _⟩
  -- On each concrete edge, reflect one of the two alleged points into the strict first half and
  -- an adjacent witness into the weak first half. Their translated sum has positive barycentric
  -- coordinates and is integral, contradicting lattice-freeness.
  fin_cases i
  · rcases triangleOppositeFacet_point_eq_lineMap hy.1 with ⟨r, hr, hyr⟩
    rcases triangleOppositeFacet_point_eq_lineMap (hz 0).1 with ⟨r', hr', hzr'⟩
    rcases integralSegmentPoints_normalize_lt_half (hverts 1) (hverts 2)
        hy.2 (hz 0).2 hyz hr hr' hyr hzr' with ⟨x, a, hxInt, ha, hxa⟩
    rcases triangleOppositeFacet_point_eq_lineMap (hz 2).1 with ⟨s, hs, hzs⟩
    have hzs' : z 2 = AffineMap.lineMap (t.points 0) (t.points 1) s := by
      simpa [show Fin.succAbove (2 : Fin 3) 1 = 1 by decide] using hzs
    have hzsRev : z 2 = AffineMap.lineMap (t.points 1) (t.points 0) (1 - s) := by
      rw [hzs']
      ext k
      simp [AffineMap.lineMap_apply_module]
      ring
    have hsRev : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> linarith [hs.1, hs.2]
    rcases integralSegmentPoint_normalize_le_half (hverts 1) (hverts 0)
        (hz 2).2 hsRev hzsRev with ⟨x', b, hx'Int, hb, hbhalf, hx'b⟩
    have hab : a + b < 1 := by linarith [ha.2, hbhalf]
    have hinside : x + x' - t.points 1 ∈ t.interior := by
      rw [hxa, hx'b]
      exact triangle_edgePairAtOne_add_sub_mem_interior t ha.1 hb.1 hab
    have hinsideT : x + x' - t.points 1 ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      exact hinside
    exact hfree.not_mem_interior
      (integerVectors_add_sub_mem hxInt hx'Int (hverts 1)) hinsideT
  · rcases triangleOppositeFacet_point_eq_lineMap hy.1 with ⟨r, hr, hyr⟩
    rcases triangleOppositeFacet_point_eq_lineMap (hz 1).1 with ⟨r', hr', hzr'⟩
    rcases integralSegmentPoints_normalize_lt_half (hverts 0) (hverts 2)
        hy.2 (hz 1).2 hyz hr hr' hyr hzr' with ⟨x, a, hxInt, ha, hxa⟩
    rcases triangleOppositeFacet_point_eq_lineMap (hz 2).1 with ⟨s, hs, hzs⟩
    rcases integralSegmentPoint_normalize_le_half (hverts 0) (hverts 1)
        (hz 2).2 hs hzs with ⟨x', b, hx'Int, hb, hbhalf, hx'b⟩
    have hab : a + b < 1 := by linarith [ha.2, hbhalf]
    have hinside : x + x' - t.points 0 ∈ t.interior := by
      rw [hxa, hx'b]
      exact triangle_edgePairAtZero_swap_add_sub_mem_interior t ha.1 hb.1 hab
    have hinsideT : x + x' - t.points 0 ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      exact hinside
    exact hfree.not_mem_interior
      (integerVectors_add_sub_mem hxInt hx'Int (hverts 0)) hinsideT
  · rcases triangleOppositeFacet_point_eq_lineMap hy.1 with ⟨r, hr, hyr⟩
    rcases triangleOppositeFacet_point_eq_lineMap (hz 2).1 with ⟨r', hr', hzr'⟩
    rcases integralSegmentPoints_normalize_lt_half (hverts 0) (hverts 1)
        hy.2 (hz 2).2 hyz hr hr' hyr hzr' with ⟨x, a, hxInt, ha, hxa⟩
    rcases triangleOppositeFacet_point_eq_lineMap (hz 1).1 with ⟨s, hs, hzs⟩
    rcases integralSegmentPoint_normalize_le_half (hverts 0) (hverts 2)
        (hz 1).2 hs hzs with ⟨x', b, hx'Int, hb, hbhalf, hx'b⟩
    have hab : a + b < 1 := by linarith [ha.2, hbhalf]
    have hinside : x + x' - t.points 0 ∈ t.interior := by
      rw [hxa, hx'b]
      exact triangle_edgePair_add_sub_mem_interior t ha.1 hb.1 hab
    have hinsideT : x + x' - t.points 0 ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      exact hinside
    exact hfree.not_mem_interior
      (integerVectors_add_sub_mem hxInt hx'Int (hverts 0)) hinsideT

/-- A maximal lattice-free
triangle cannot have exactly vertices `0` and `1` integral when the edge opposite vertex `2`
has at most one intrinsic lattice point. -/
private lemma triangle_twoIntegralVerticesZeroOne_impossible
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T)
    (h0 : t.points 0 ∈ ℤ^2)
    (h1 : t.points 1 ∈ ℤ^2)
    (h2 : t.points 2 ∉ ℤ^2)
    (hno2 : ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
      (triangle_opposite_facet t 2)) :
    False := by
  classical
  rcases triangleFacetLatticeWitnesses ht hT_maximal with ⟨z, hz⟩
  rcases triangleOppositeFacet_point_eq_lineMap (hz 2).1 with ⟨a, ha, hza⟩
  have hza' : z 2 = AffineMap.lineMap (t.points 0) (t.points 1) a := by
    simpa [show Fin.succAbove (2 : Fin 3) 1 = 1 by decide] using hza
  let zr : Fin 2 → ℝ := t.points 0 + t.points 1 - z 2
  let ar : ℝ := 1 - a
  have hzrInt : zr ∈ ℤ^2 := integerVectors_add_sub_mem h0 h1 (hz 2).2
  have har : ar ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [ar]
      linarith [ha.2]
    · dsimp [ar]
      linarith [ha.1]
  have hzrLine : zr = AffineMap.lineMap (t.points 0) (t.points 1) ar := by
    simp only [zr]
    rw [hza']
    ext k
    simp [ar, AffineMap.lineMap_apply_module]
    ring
  have hzrIntr : zr ∈ intrinsicInterior ℝ (triangle_opposite_facet t 2) := by
    rw [hzrLine]
    exact triangleOppositeFacet_lineMap_mem_intrinsicInterior har
  have hzrEq : zr = z 2 := by
    by_contra hne
    apply hno2
    exact ⟨zr, z 2, hne, ⟨hzrIntr, hzrInt⟩, hz 2⟩
  have haHalf : a = (1 : ℝ) / 2 := by
    have hlineeq :
        AffineMap.lineMap (t.points 0) (t.points 1) ar =
          AffineMap.lineMap (t.points 0) (t.points 1) a := by
      calc
        AffineMap.lineMap (t.points 0) (t.points 1) ar = zr := hzrLine.symm
        _ = z 2 := hzrEq
        _ = AffineMap.lineMap (t.points 0) (t.points 1) a := hza'
    have hp01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
    have harEq : ar = a := (AffineMap.lineMap_injective ℝ hp01) hlineeq
    dsimp [ar] at harEq
    linarith
  have hz2Half : z 2 = AffineMap.lineMap (t.points 0) (t.points 1) ((1 : ℝ) / 2) := by
    rw [hza', haHalf]
  rcases triangleOppositeFacet_point_eq_lineMap (hz 1).1 with ⟨b₀, hb₀, hzb⟩
  rcases integerSegmentPoint_normalize_gt_half h0 h2 (hz 1).2 hb₀ hzb with
    ⟨x₀, b, hx₀Int, hb, hx₀Line⟩
  rcases triangleOppositeFacet_point_eq_lineMap (hz 0).1 with ⟨c₀, hc₀, hzc⟩
  rcases integerSegmentPoint_normalize_gt_half h1 h2 (hz 0).2 hc₀ hzc with
    ⟨x₁, c, hx₁Int, hc, hx₁Line⟩
  have hfull : affineSpan ℝ T = ⊤ :=
    triangleAffineSpan_eq_top_of_has_triangle_vertices ht
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp
        hT_maximal with
    ⟨_, hfree, _⟩
  -- Compare the two normalized edge parameters. A strict inequality produces an integral
  -- interior point; equality produces a second integral point on the integral edge.
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · let q : Fin 2 → ℝ := x₁ + z 2 - x₀
    have hqInt : q ∈ ℤ^2 := by
      exact integerVectors_add_sub_mem hx₁Int (hz 2).2 hx₀Int
    let w : Fin 3 → ℝ := ![b - 1 / 2, 3 / 2 - c, c - b]
    have hsum : ∑ i, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      ring
    have hpos : ∀ i, 0 < w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith [hb.1, hc.2]
    have hqEq : q = Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [q, w, hz2Half, hx₀Line, hx₁Line, Fin.sum_univ_three,
        AffineMap.lineMap_apply_module]
      ring
    have hqInside : q ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      rw [hqEq]
      exact triangleAffineCombination_mem_interior_of_pos t hsum hpos
    exact hfree.not_mem_interior hqInt hqInside
  · let q : Fin 2 → ℝ := x₀ + z 2 - x₁
    let d : ℝ := b - 1 / 2
    have hd : d ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · dsimp [d]
        linarith [hb.1]
      · dsimp [d]
        linarith [hb.2]
    have hqInt : q ∈ ℤ^2 :=
      integerVectors_add_sub_mem hx₀Int (hz 2).2 hx₁Int
    have hqLine : q = AffineMap.lineMap (t.points 0) (t.points 1) d := by
      ext k
      simp [q, d, hz2Half, hx₀Line, hx₁Line, hbc,
        AffineMap.lineMap_apply_module]
      ring
    have hqIntr : q ∈ intrinsicInterior ℝ (triangle_opposite_facet t 2) := by
      rw [hqLine]
      exact triangleOppositeFacet_lineMap_mem_intrinsicInterior hd
    have hqNe : q ≠ z 2 := by
      intro hqz
      rw [hqLine, hz2Half] at hqz
      have hp01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
      have hdHalf := (AffineMap.lineMap_injective ℝ hp01) hqz
      dsimp [d] at hdHalf
      linarith [hb.2]
    apply hno2
    exact ⟨q, z 2, hqNe, ⟨hqIntr, hqInt⟩, hz 2⟩
  · let q : Fin 2 → ℝ := x₀ + z 2 - x₁
    have hqInt : q ∈ ℤ^2 :=
      integerVectors_add_sub_mem hx₀Int (hz 2).2 hx₁Int
    let w : Fin 3 → ℝ := ![3 / 2 - b, c - 1 / 2, b - c]
    have hsum : ∑ i, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      ring
    have hpos : ∀ i, 0 < w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith [hb.2, hc.1]
    have hqEq : q = Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [q, w, hz2Half, hx₀Line, hx₁Line, Fin.sum_univ_three,
        AffineMap.lineMap_apply_module]
      ring
    have hqInside : q ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      rw [hqEq]
      exact triangleAffineCombination_mem_interior_of_pos t hsum hpos
    exact hfree.not_mem_interior hqInt hqInside

/-- A maximal lattice-free
triangle cannot have only its vertex `0` integral when the two facets incident to that vertex
each have at most one intrinsic lattice point. -/
private lemma triangle_oneIntegralVertexZero_impossible
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T)
    (h0 : t.points 0 ∈ ℤ^2)
    (h1 : t.points 1 ∉ ℤ^2)
    (h2 : t.points 2 ∉ ℤ^2)
    (hno1 : ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
      (triangle_opposite_facet t 1))
    (hno2 : ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
      (triangle_opposite_facet t 2)) :
    False := by
  classical
  rcases triangleFacetLatticeWitnesses ht hT_maximal with ⟨z, hz⟩
  rcases triangleOppositeFacet_point_eq_lineMap (hz 0).1 with ⟨a, ha, hza⟩
  rcases triangleOppositeFacet_point_eq_lineMap (hz 1).1 with ⟨b₀, hb₀, hzb⟩
  rcases integerSegmentPoint_normalize_gt_half h0 h2 (hz 1).2 hb₀ hzb with
    ⟨x₁, b, hx₁Int, hb, hx₁Line⟩
  rcases triangleOppositeFacet_point_eq_lineMap (hz 2).1 with ⟨c₀, hc₀, hzc⟩
  rcases integerSegmentPoint_normalize_gt_half h0 h1 (hz 2).2 hc₀ hzc with
    ⟨x₂, c, hx₂Int, hc, hx₂Line⟩
  have hx₁Intr : x₁ ∈ intrinsicInterior ℝ (triangle_opposite_facet t 1) := by
    rw [hx₁Line]
    exact triangleOppositeFacet_lineMap_mem_intrinsicInterior ⟨by linarith [hb.1], hb.2⟩
  have hx₂Intr : x₂ ∈ intrinsicInterior ℝ (triangle_opposite_facet t 2) := by
    rw [hx₂Line]
    exact triangleOppositeFacet_lineMap_mem_intrinsicInterior ⟨by linarith [hc.1], hc.2⟩
  have hfull : affineSpan ℝ T = ⊤ :=
    triangleAffineSpan_eq_top_of_has_triangle_vertices ht
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp
        hT_maximal with
    ⟨hpoly, hfree, _⟩
  have hconv : Convex ℝ T := is_maximal_lattice_free.convex hT_maximal
  have hmidDistinct :
      ∀ {i j : Fin 3} {x y : Fin 2 → ℝ}, i ≠ j →
        x ∈ intrinsicInterior ℝ (triangle_opposite_facet t i) →
        y ∈ intrinsicInterior ℝ (triangle_opposite_facet t j) →
        midpoint ℝ x y ∉ ℤ^2 := by
    intro i j x y hij hxi hyj hmidInt
    have hfacets : triangle_opposite_facet t i ≠ triangle_opposite_facet t j := by
      intro heq
      exact hij (triangleOppositeFacet_injective t heq)
    have hmidInterior : midpoint ℝ x y ∈ interior T :=
      midpoint_memInterior_of_distinctFacetInteriorPoints hpoly hconv hfull
        (triangleOppositeFacet_isFacetOf ht i) (triangleOppositeFacet_isFacetOf ht j)
        hfacets hxi hyj
    exact hfree.not_mem_interior hmidInt hmidInterior
  have hmid0z : midpoint ℝ (t.points 0) (z 0) ∉ ℤ^2 := by
    intro hmidInt
    have hmidInterior : midpoint ℝ (t.points 0) (z 0) ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      exact triangleMidpoint_vertex_oppositeFacet_mem_interior (hz 0).1
    exact hfree.not_mem_interior hmidInt hmidInterior
  have hmid0x₁ : midpoint ℝ (t.points 0) x₁ ∉ ℤ^2 := by
    intro hmidInt
    have hm := triangleMidpoint_edgeEndpoint_mem_intrinsicInterior_ne (i := 1) (j := 0) hx₁Intr
    apply hno1
    exact ⟨midpoint ℝ (t.points 0) x₁, x₁, hm.2, ⟨hm.1, hmidInt⟩, ⟨hx₁Intr, hx₁Int⟩⟩
  have hmid0x₂ : midpoint ℝ (t.points 0) x₂ ∉ ℤ^2 := by
    intro hmidInt
    have hm := triangleMidpoint_edgeEndpoint_mem_intrinsicInterior_ne (i := 2) (j := 0) hx₂Intr
    apply hno2
    exact ⟨midpoint ℝ (t.points 0) x₂, x₂, hm.2, ⟨hm.1, hmidInt⟩, ⟨hx₂Intr, hx₂Int⟩⟩
  let p : Fin 4 → (Fin 2 → ℝ) := ![t.points 0, z 0, x₁, x₂]
  have hpInt : ∀ i, p i ∈ ℤ^2 := by
    intro i
    fin_cases i
    · exact h0
    · exact (hz 0).2
    · exact hx₁Int
    · exact hx₂Int
  have hpMid : ∀ i j, i ≠ j → midpoint ℝ (p i) (p j) ∉ ℤ^2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hmid0z
    · exact hmid0x₁
    · exact hmid0x₂
    · have hmid0z' := hmid0z
      rw [midpoint_comm] at hmid0z'
      simpa [p] using hmid0z'
    · exact (hij rfl).elim
    · exact hmidDistinct (by decide) (hz 0).1 hx₁Intr
    · exact hmidDistinct (by decide) (hz 0).1 hx₂Intr
    · have hmid0x₁' := hmid0x₁
      rw [midpoint_comm] at hmid0x₁'
      simpa [p] using hmid0x₁'
    · have hmidDistinct' := hmidDistinct (by decide) (hz 0).1 hx₁Intr
      rw [midpoint_comm] at hmidDistinct'
      simpa [p] using hmidDistinct'
    · exact (hij rfl).elim
    · exact hmidDistinct (by decide) hx₁Intr hx₂Intr
    · have hmid0x₂' := hmid0x₂
      rw [midpoint_comm] at hmid0x₂'
      simpa [p] using hmid0x₂'
    · have hmidDistinct' := hmidDistinct (by decide) (hz 0).1 hx₂Intr
      rw [midpoint_comm] at hmidDistinct'
      simpa [p] using hmidDistinct'
    · have hmidDistinct' := hmidDistinct (by decide) hx₁Intr hx₂Intr
      rw [midpoint_comm] at hmidDistinct'
      simpa [p] using hmidDistinct'
    · exact (hij rfl).elim
  let H : Fin 2 → ℝ := fun k ↦
    (t.points 0 k + z 0 k + x₁ k + x₂ k) / 2
  have hHInt : H ∈ ℤ^2 := by
    simpa [H, p] using fourIntegralPoints_halfSum_mem_integerVectors p hpInt hpMid
  have hsubInt : ∀ {x : Fin 2 → ℝ}, x ∈ ℤ^2 → H - x ∈ ℤ^2 := by
    intro x hx
    have hzero_cast : (0 : Fin 2 → ℝ) = Int.cast ∘ (0 : Fin 2 → ℤ) := by
      funext k
      simp
    have hzero : (0 : Fin 2 → ℝ) ∈ ℤ^2 :=
      (mem_integerVectors_iff).2 ⟨0, hzero_cast⟩
    simpa using integerVectors_add_sub_mem hHInt hzero hx
  have hminusX₂Interior (hac : a + c < 1) : H - x₂ ∈ t.interior := by
    let w : Fin 3 → ℝ := ![(1 - b + c) / 2, (1 - a - c) / 2, (a + b) / 2]
    have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hpos : ∀ i, 0 < w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith [ha.1, hb.1, hb.2, hc.1]
    have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
    have heq : H - x₂ = Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [H, w, hza, hx₁Line, hx₂Line, Fin.sum_univ_three,
        AffineMap.lineMap_apply_module]
      ring
    rwa [heq]
  have hminusZInterior (hac : 1 < a + c) (hab : a < b) : H - z 0 ∈ t.interior := by
    let w : Fin 3 → ℝ := ![(3 - b - c) / 2, (a + c - 1) / 2, (b - a) / 2]
    have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hpos : ∀ i, 0 < w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith [hb.2, hc.2]
    have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
    have heq : H - z 0 = Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [H, w, hza, hx₁Line, hx₂Line, Fin.sum_univ_three,
        AffineMap.lineMap_apply_module]
      ring
    rwa [heq]
  have hminusX₁Interior (hba : b < a) : H - x₁ ∈ t.interior := by
    let w : Fin 3 → ℝ := ![(1 + b - c) / 2, (1 - a + c) / 2, (a - b) / 2]
    have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hpos : ∀ i, 0 < w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith [ha.1, ha.2, hb.1, hc.1, hc.2]
    have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
    have heq : H - x₁ = Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [H, w, hza, hx₁Line, hx₂Line, Fin.sum_univ_three,
        AffineMap.lineMap_apply_module]
      ring
    rwa [heq]
  by_cases hac : a + c < 1
  · have hinside : H - x₂ ∈ interior T := by
      rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
      exact hminusX₂Interior hac
    exact hfree.not_mem_interior (hsubInt hx₂Int) hinside
  · have hacge : 1 ≤ a + c := le_of_not_gt hac
    by_cases hab : a < b
    · by_cases haceq : a + c = 1
      · let d : ℝ := (a + b) / 2
        have hd : d ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor <;> dsimp [d] <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have heqLine : H - x₂ = AffineMap.lineMap (t.points 0) (t.points 2) d := by
          have hc_eq : c = 1 - a := by linarith
          ext k
          simp [H, d, hza, hx₁Line, hx₂Line, hc_eq,
            AffineMap.lineMap_apply_module]
          ring
        have hIntr : H - x₂ ∈ intrinsicInterior ℝ (triangle_opposite_facet t 1) := by
          rw [heqLine]
          exact triangleOppositeFacet_lineMap_mem_intrinsicInterior hd
        have hne : H - x₂ ≠ x₁ := by
          intro heq
          rw [heqLine, hx₁Line] at heq
          have hp02 : t.points 0 ≠ t.points 2 := t.independent.injective.ne (by decide)
          have hdEq := (AffineMap.lineMap_injective ℝ hp02) heq
          dsimp [d] at hdEq
          linarith
        apply hno1
        exact ⟨H - x₂, x₁, hne, ⟨hIntr, hsubInt hx₂Int⟩, ⟨hx₁Intr, hx₁Int⟩⟩
      · have hacgt : 1 < a + c := lt_of_le_of_ne hacge (Ne.symm haceq)
        have hinside : H - z 0 ∈ interior T := by
          rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
          exact hminusZInterior hacgt hab
        exact hfree.not_mem_interior (hsubInt (hz 0).2) hinside
    · have hba : b ≤ a := le_of_not_gt hab
      by_cases habeq : a = b
      · let d : ℝ := (1 - a + c) / 2
        have hd : d ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor <;> dsimp [d] <;> linarith [ha.1, ha.2, hc.1, hc.2]
        have heqLine : H - x₁ = AffineMap.lineMap (t.points 0) (t.points 1) d := by
          ext k
          simp [H, d, hza, hx₁Line, hx₂Line, habeq,
            AffineMap.lineMap_apply_module]
          ring
        have hIntr : H - x₁ ∈ intrinsicInterior ℝ (triangle_opposite_facet t 2) := by
          rw [heqLine]
          exact triangleOppositeFacet_lineMap_mem_intrinsicInterior hd
        have hne : H - x₁ ≠ x₂ := by
          intro heq
          rw [heqLine, hx₂Line] at heq
          have hp01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
          have hdEq := (AffineMap.lineMap_injective ℝ hp01) heq
          dsimp [d] at hdEq
          linarith [hacge, hb.1, hc.1]
        apply hno2
        exact ⟨H - x₁, x₂, hne, ⟨hIntr, hsubInt hx₁Int⟩, ⟨hx₂Intr, hx₂Int⟩⟩
      · have hbagt : b < a := lt_of_le_of_ne hba (Ne.symm habeq)
        have hinside : H - x₁ ∈ interior T := by
          rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
          exact hminusX₁Interior hbagt
        exact hfree.not_mem_interior (hsubInt hx₁Int) hinside

/-- If both an integral and a
nonintegral vertex occur, then some nonintegral vertex has two intrinsic lattice points on its
opposite edge. -/
lemma exists_nonintegral_vertex_with_two_opposite_points
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T)
    (hfrac : ∃ i : Fin 3, t.points i ∉ ℤ^2)
    (hint : ∃ j : Fin 3, t.points j ∈ ℤ^2) :
    ∃ i : Fin 3,
      t.points i ∉ ℤ^2 ∧
        facet_has_two_distinct_integer_points_in_intrinsicInterior
          (triangle_opposite_facet t i) := by
  classical
  by_contra hnone
  have hno : ∀ i : Fin 3, t.points i ∉ ℤ^2 →
      ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
        (triangle_opposite_facet t i) := by
    intro i hi htwo
    exact hnone ⟨i, hi, htwo⟩
  have hnotall : ¬ ∀ i : Fin 3, t.points i ∈ ℤ^2 := by
    intro hall
    rcases hfrac with ⟨i, hi⟩
    exact hi (hall i)
  have hone (e : Fin 3 ≃ Fin 3)
      (h0 : t.points (e.symm 0) ∈ ℤ^2)
      (h1 : t.points (e.symm 1) ∉ ℤ^2)
      (h2 : t.points (e.symm 2) ∉ ℤ^2)
      (hno1 : ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
        (triangle_opposite_facet t (e.symm 1)))
      (hno2 : ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
        (triangle_opposite_facet t (e.symm 2))) : False := by
    -- Reindex so the sole integral vertex is vertex `0`, then use the fixed-index parity lemma.
    apply triangle_oneIntegralVertexZero_impossible
      (t := t.reindex e) (hasTriangleVertices_reindex ht e) hT_maximal
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa [triangleOppositeFacet_reindex] using hno1
    · simpa [triangleOppositeFacet_reindex] using hno2
  have htwo (e : Fin 3 ≃ Fin 3)
      (h0 : t.points (e.symm 0) ∈ ℤ^2)
      (h1 : t.points (e.symm 1) ∈ ℤ^2)
      (h2 : t.points (e.symm 2) ∉ ℤ^2)
      (hno2 : ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
        (triangle_opposite_facet t (e.symm 2))) : False := by
    -- Reindex so the two integral vertices are `0` and `1`, then use the edge-midpoint lemma.
    apply triangle_twoIntegralVerticesZeroOne_impossible
      (t := t.reindex e) (hasTriangleVertices_reindex ht e) hT_maximal
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa [triangleOppositeFacet_reindex] using hno2
  rcases hint with ⟨j, hj⟩
  have hswap12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hswap02 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hswap01 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  -- There are only three possible positions of the known integral vertex. In each position the
  -- other two integrality tests select one of the two normalized fixed-index contradictions.
  fin_cases j
  · by_cases h1 : t.points 1 ∈ ℤ^2
    · by_cases h2 : t.points 2 ∈ ℤ^2
      · apply hnotall
        intro i
        fin_cases i
        · exact hj
        · exact h1
        · exact h2
      · exact htwo (Equiv.refl (Fin 3)) hj h1 h2 (hno 2 h2)
    · by_cases h2 : t.points 2 ∈ ℤ^2
      · refine htwo (Equiv.swap 1 2) ?_ ?_ ?_ ?_
        · simpa [hswap12] using hj
        · simpa [hswap12] using h2
        · simpa [hswap12] using h1
        · simpa [hswap12] using hno 1 h1
      · exact hone (Equiv.refl (Fin 3)) hj h1 h2 (hno 1 h1) (hno 2 h2)
  · by_cases h0 : t.points 0 ∈ ℤ^2
    · by_cases h2 : t.points 2 ∈ ℤ^2
      · apply hnotall
        intro i
        fin_cases i
        · exact h0
        · exact hj
        · exact h2
      · exact htwo (Equiv.refl (Fin 3)) h0 hj h2 (hno 2 h2)
    · by_cases h2 : t.points 2 ∈ ℤ^2
      · refine htwo (Equiv.swap 0 2) ?_ ?_ ?_ ?_
        · simpa [hswap02] using h2
        · simpa [hswap02] using hj
        · simpa [hswap02] using h0
        · simpa [hswap02] using hno 0 h0
      · refine hone (Equiv.swap 0 1) ?_ ?_ ?_ ?_ ?_
        · simpa [hswap01] using hj
        · simpa [hswap01] using h0
        · simpa [hswap01] using h2
        · simpa [hswap01] using hno 0 h0
        · simpa [hswap01] using hno 2 h2
  · by_cases h0 : t.points 0 ∈ ℤ^2
    · by_cases h1 : t.points 1 ∈ ℤ^2
      · apply hnotall
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact hj
      · refine htwo (Equiv.swap 1 2) ?_ ?_ ?_ ?_
        · simpa [hswap12] using h0
        · simpa [hswap12] using hj
        · simpa [hswap12] using h1
        · simpa [hswap12] using hno 1 h1
    · by_cases h1 : t.points 1 ∈ ℤ^2
      · refine htwo (Equiv.swap 0 2) ?_ ?_ ?_ ?_
        · simpa [hswap02] using hj
        · simpa [hswap02] using h1
        · simpa [hswap02] using h0
        · simpa [hswap02] using hno 0 h0
      · refine hone (Equiv.swap 0 2) ?_ ?_ ?_ ?_ ?_
        · simpa [hswap02] using hj
        · simpa [hswap02] using h1
        · simpa [hswap02] using h0
        · simpa [hswap02] using hno 1 h1
        · simpa [hswap02] using hno 0 h0

/-- A maximal lattice-free triangle with a nonintegral vertex either has two lattice points in
the relative interior of an opposite edge to a nonintegral vertex or contains exactly three
lattice points with one in the relative interior of each facet. -/
private lemma nonintegralVertex_force_caseB_or_caseC
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_maximal : is_maximal_lattice_free T)
    (hfrac : ∃ i : Fin 3, t.points i ∉ ℤ^2) :
    nonintegralVertexWithTwoOppositePoints T ∨ threeLatticePointsAndUniqueFacetPoints T := by
  by_cases hcaseb :
      ∃ i : Fin 3,
        t.points i ∉ ℤ^2 ∧
          facet_has_two_distinct_integer_points_in_intrinsicInterior
            (triangle_opposite_facet t i)
  · -- This is exactly case (b) once the opposite edge is recorded as a facet of `T`.
    left
    rcases hcaseb with ⟨i, hi_nonint, hi_two⟩
    exact ⟨t, ht, i, hi_nonint, triangleOppositeFacet_isFacetOf ht i, hi_two⟩
  · -- Once case (b) is excluded, first rule out mixed vertex integrality and then enumerate the
    -- lattice points from the three unique edge witnesses.
    by_cases hint : ∃ j : Fin 3, t.points j ∈ ℤ^2
    · exfalso
      exact hcaseb (exists_nonintegral_vertex_with_two_opposite_points ht hT_maximal hfrac hint)
    · right
      have hall : ∀ i : Fin 3, t.points i ∉ ℤ^2 := by
        intro i
        by_contra hi
        exact hint ⟨i, hi⟩
      have hnoCaseB :
          ∀ i : Fin 3,
            ¬ facet_has_two_distinct_integer_points_in_intrinsicInterior
              (triangle_opposite_facet t i) := by
        intro i hi_two
        exact hcaseb ⟨i, hall i, hi_two⟩
      have hz : ∃ z : Fin 3 → (Fin 2 → ℝ),
          ∀ i : Fin 3,
            z i ∈ intrinsicInterior ℝ (triangle_opposite_facet t i) ∧ z i ∈ ℤ^2 :=
        triangleFacetLatticeWitnesses ht hT_maximal
      rcases hz with ⟨z, hz⟩
      have hfull : affineSpan ℝ T = ⊤ :=
        triangleAffineSpan_eq_top_of_has_triangle_vertices ht
      rcases
          (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp
            hT_maximal with
        ⟨hpoly, hfree, _⟩
      have hconv : Convex ℝ T := is_maximal_lattice_free.convex hT_maximal
      -- Lattice-freeness makes every lattice point a nonvertex boundary point; unique edge
      -- membership then identifies it with one of the three chosen facet witnesses.
      have hpoints : T ∩ ℤ^2 = Set.range z := by
        ext x
        constructor
        · rintro ⟨hxT, hxInt⟩
          have hx_not_interior : x ∉ t.interior := by
            intro hx
            have hx' : x ∈ interior T := by
              rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
              exact hx
            exact hfree.not_mem_interior hxInt hx'
          have hx_not_vertex : ∀ i : Fin 3, x ≠ t.points i := by
            intro i hxi
            apply hall i
            rw [← hxi]
            exact hxInt
          rcases boundaryPoint_liesInUniqueOppositeFacet ht hxT hx_not_interior hx_not_vertex with
            ⟨i, hxi, _⟩
          have hxIntrinsic : x ∈ intrinsicInterior ℝ (triangle_opposite_facet t i) :=
            triangleOppositeFacet_nonvertex_mem_intrinsicInterior hxi hx_not_vertex
          have hxeq : x = z i := by
            by_contra hxne
            apply hnoCaseB i
            exact ⟨x, z i, hxne, ⟨hxIntrinsic, hxInt⟩, hz i⟩
          exact ⟨i, hxeq.symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨triangleOppositeFacet_subset ht i (intrinsicInterior_subset (hz i).1), (hz i).2⟩
      have hz_injective : Function.Injective z := by
        intro i j hzij
        by_contra hij
        have hfacets_ne :
            triangle_opposite_facet t i ≠ triangle_opposite_facet t j := by
          intro hfacets
          exact hij (triangleOppositeFacet_injective t hfacets)
        have hmidInterior : midpoint ℝ (z i) (z j) ∈ interior T :=
          midpoint_memInterior_of_distinctFacetInteriorPoints hpoly hconv hfull
            (triangleOppositeFacet_isFacetOf ht i) (triangleOppositeFacet_isFacetOf ht j)
            hfacets_ne (hz i).1 (hz j).1
        have hziInterior : z i ∈ interior T := by
          simpa [hzij] using hmidInterior
        exact hfree.not_mem_interior (hz i).2 hziInterior
      -- The range description and injectivity give exactly three points; the facet classifier
      -- transports edgewise uniqueness to every abstract facet.
      constructor
      · rw [hpoints, ← Set.image_univ]
        rw [hz_injective.encard_image, Set.encard_univ]
        simp
      · intro F hF
        rcases triangleFacet_eq_oppositeFacet ht hT_maximal hF with ⟨i, rfl⟩
        refine ⟨z i, hz i, ?_⟩
        intro y hy
        by_contra hyz
        apply hnoCaseB i
        exact ⟨z i, y, Ne.symm hyz, hz i, hy⟩

/-- Let `T` be a maximal lattice-free convex set in `ℝ²` which is a triangle.
Then `T` satisfies one of the following three alternatives: it has integral vertices and exactly
one embedded integer point in the relative interior of each facet, or some nonintegral vertex has
an opposite facet with at least two embedded integer points in its relative interior, or `T`
contains exactly three embedded integer points with one in the relative interior of each facet. -/
theorem trichotomy
    (T : Set (Fin 2 → ℝ))
    (hT_maximal : is_maximal_lattice_free T)
    (hT_triangle : is_triangle T) :
    integralVerticesAndUniqueFacetPoints T ∨ nonintegralVertexWithTwoOppositePoints T ∨ threeLatticePointsAndUniqueFacetPoints T := by
  rcases hT_triangle with ⟨t, ht⟩
  by_cases hverts : ∀ i : Fin 3, t.points i ∈ ℤ^2
  · left
    exact integralVertices_force_caseA ht hT_maximal hverts
  · right
    have hfrac : ∃ i : Fin 3, t.points i ∉ ℤ^2 := by
      by_contra hno
      apply hverts
      intro i
      by_contra hi
      exact hno ⟨i, hi⟩
    exact nonintegralVertex_force_caseB_or_caseC ht hT_maximal hfrac

open ReasLib.CoefficientGcd
open ReasLib.Optimization.IntegerProgramming.LatticeTriangle
open scoped Matrix

/-- If both coordinates of an integer vector are even, then its
coordinate gcd is divisible by `2`. -/
private lemma two_dvd_coefficientGcd_of_even
    (z : (Fin 2 → ℤ))
    (hz : ∀ i : Fin 2, Even (z i)) :
    (2 : ℤ) ∣ coefficientGcd z := by
  -- The coordinate gcd is divisible by every common divisor of the two displayed coordinates.
  rw [coefficientGcd]
  refine Finset.dvd_gcd ?_
  intro i hi
  fin_cases i
  · simpa using (hz 0).two_dvd
  · simpa using (hz 1).two_dvd

/-- A strict line parameter on a triangle edge is an intrinsic-interior
point of the corresponding explicit segment. -/
private lemma triangleEdge_lineMap_mem_intrinsicInterior
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap (t.points (Fin.succAbove i 0))
        (t.points (Fin.succAbove i 1)) r ∈
      intrinsicInterior ℝ
        (segment ℝ (t.points (Fin.succAbove i 0)) (t.points (Fin.succAbove i 1))) := by
  -- Read the opposite-edge intrinsic-interior lemma through the explicit segment model.
  simpa [triangleOppositeFacet_eq_segment] using
    (triangleOppositeFacet_lineMap_mem_intrinsicInterior (t := t) (i := i) hr)

/-- The facet-uniqueness hypothesis can be read directly on each
explicit edge segment of the realized triangle. -/
private lemma facetUniqueIntegerPoint_of_triangleOppositeFacet
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (i : Fin 3) :
    facet_has_unique_integer_point_in_intrinsicInterior (triangle_opposite_facet t i) →
    facet_has_unique_integer_point_in_intrinsicInterior
      (segment ℝ (t.points (Fin.succAbove i 0)) (t.points (Fin.succAbove i 1))) := by
  intro hfacet
  simpa [triangleOppositeFacet_eq_segment] using hfacet

/-- The three explicit triangle edges inherit the facet-uniqueness
hypothesis from the ambient triangle. -/
private lemma triangleEdge_uniqueIntegerPoint
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (hT_facets : facets_have_unique_integer_point_in_intrinsicInterior T) :
    facet_has_unique_integer_point_in_intrinsicInterior (segment ℝ (t.points 0) (t.points 1)) ∧
      facet_has_unique_integer_point_in_intrinsicInterior (segment ℝ (t.points 0) (t.points 2)) ∧
        facet_has_unique_integer_point_in_intrinsicInterior
          (segment ℝ (t.points 1) (t.points 2)) := by
  -- Read each abstract facet condition on `T` through the explicit opposite-edge model.
  have h01 :
      facet_has_unique_integer_point_in_intrinsicInterior
        (segment ℝ (t.points 0) (t.points 1)) := by
    apply facetUniqueIntegerPoint_of_triangleOppositeFacet (t := t) 2
    exact hT_facets _ (triangleOppositeFacet_isFacetOf ht 2)
  have h02 :
      facet_has_unique_integer_point_in_intrinsicInterior
        (segment ℝ (t.points 0) (t.points 2)) := by
    apply facetUniqueIntegerPoint_of_triangleOppositeFacet (t := t) 1
    exact hT_facets _ (triangleOppositeFacet_isFacetOf ht 1)
  have h12 :
      facet_has_unique_integer_point_in_intrinsicInterior
        (segment ℝ (t.points 1) (t.points 2)) := by
    apply facetUniqueIntegerPoint_of_triangleOppositeFacet (t := t) 0
    exact hT_facets _ (triangleOppositeFacet_isFacetOf ht 0)
  exact ⟨h01, h02, h12⟩


/-- A chosen doubled half-edge on one triangle edge is primitive, since
any nontrivial common divisor would create a second integral point in the relative interior of that
edge. -/
private lemma chosenHalfEdge_coefficientGcd_eq_one
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {u : (Fin 2 → ℤ)}
    (hverts : ∀ j : Fin 3, t.points j ∈ ℤ^2)
    (hu :
      t.points (Fin.succAbove i 1) - t.points (Fin.succAbove i 0) =
        fun j ↦ (2 : ℝ) * (u j : ℝ))
    (hseg :
      facet_has_unique_integer_point_in_intrinsicInterior
        (segment ℝ (t.points (Fin.succAbove i 0)) (t.points (Fin.succAbove i 1)))) :
    coefficientGcd u = 1 := by
  let p : (Fin 2 → ℝ) := t.points (Fin.succAbove i 0)
  let q : (Fin 2 → ℝ) := t.points (Fin.succAbove i 1)
  have hp_int : p ∈ ℤ^2 := by
    simpa [p] using hverts (Fin.succAbove i 0)
  have hq_int : q ∈ ℤ^2 := by
    simpa [q] using hverts (Fin.succAbove i 1)
  have hpq_ne : p ≠ q := by
    simpa [p, q, Affine.Simplex.faceOpposite_point_eq_point_succAbove] using
      (t.faceOpposite i).independent.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have hu_nonzero : u ≠ 0 := by
    intro hu_zero
    apply hpq_ne
    ext j
    have huj := congrFun hu j
    simp [p, q, hu_zero] at huj
    linarith
  have hmid_eq :
      midpoint ℝ p q = fun j ↦ p j + (u j : ℝ) := by
    funext j
    have huj := congrFun hu j
    simp [p, q, midpoint, AffineMap.lineMap_apply_module] at huj ⊢
    linarith
  have hmid_int : midpoint ℝ p q ∈ ℤ^2 := by
    rcases (mem_integerVectors_iff).1 hp_int with ⟨zp, hp_eq⟩
    refine (mem_integerVectors_iff).2 ?_
    refine ⟨fun j ↦ zp j + u j, ?_⟩
    funext j
    have hpj : p j = (zp j : ℝ) := by
      simpa [p, hp_eq] using congrFun hp_eq j
    rw [hmid_eq]
    change p j + (u j : ℝ) = ((zp j + u j : ℤ) : ℝ)
    rw [hpj, Int.cast_add]
  have hmid_intr :
      midpoint ℝ p q ∈ intrinsicInterior ℝ (segment ℝ p q) := by
    -- The midpoint is the edge line-map value at parameter `1 / 2`.
    simpa [p, q, midpoint, AffineMap.lineMap_apply_module] using
      (triangleEdge_lineMap_mem_intrinsicInterior (t := t) (i := i)
        (r := (1 / 2 : ℝ)) (by constructor <;> norm_num))
  rcases hseg with ⟨x, hx, huniq⟩
  have hmid_unique : midpoint ℝ p q = x := huniq _ ⟨hmid_intr, hmid_int⟩
  by_contra hg_one
  have hg_eq :
      coefficientGcd u = (Int.gcd (u 0) (u 1) : ℤ) := by
    rw [← Fin.cons_self_tail u, coefficientGcd_cons]
    simp [coefficientGcd, Finset.univ_unique, Int.gcd, ← Int.abs_eq_normalize]
    rw [← Int.natCast_natAbs (Fin.tail u 0)]
    rfl
  have hg_nonneg : 0 ≤ coefficientGcd u := by
    rw [hg_eq]
    exact_mod_cast Nat.zero_le (Int.gcd (u 0) (u 1))
  have hg_ne_zero : coefficientGcd u ≠ 0 := coefficientGcd_ne_zero_of_nonzero u hu_nonzero
  have hg_gt_one : 1 < coefficientGcd u := by
    omega
  rcases coefficientGcd_dvd u 0 with ⟨z0, hz0⟩
  rcases coefficientGcd_dvd u 1 with ⟨z1, hz1⟩
  let z : (Fin 2 → ℤ) := ![z0, z1]
  have hu_div : u = fun j ↦ coefficientGcd u * z j := by
    funext j
    fin_cases j
    · simp [z, hz0]
    · simp [z, hz1]
  let y : (Fin 2 → ℝ) := fun j ↦ p j + (z j : ℝ)
  have hy_int : y ∈ ℤ^2 := by
    rcases (mem_integerVectors_iff).1 hp_int with ⟨zp, hp_eq⟩
    refine (mem_integerVectors_iff).2 ?_
    refine ⟨fun j ↦ zp j + z j, ?_⟩
    funext j
    have hpj : p j = (zp j : ℝ) := by
      simpa [p, hp_eq] using congrFun hp_eq j
    simp [y, hpj, Int.cast_add]
  have hden_pos : 0 < (2 * coefficientGcd u : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < 2 * coefficientGcd u by omega)
  have hr :
      ((2 * coefficientGcd u : ℝ)⁻¹) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · simpa [one_div] using
        (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < 2 * coefficientGcd u by
          exact_mod_cast (show (1 : ℤ) < 2 * coefficientGcd u by omega)))
  have hy_line :
      y = AffineMap.lineMap p q ((2 * coefficientGcd u : ℝ)⁻¹) := by
    ext j
    have huj := congrFun hu j
    have hzj := congrFun hu_div j
    have hdiff :
        q j - p j = (2 * coefficientGcd u : ℝ) * (z j : ℝ) := by
      calc
        q j - p j = (2 : ℝ) * (u j : ℝ) := huj
        _ = (2 : ℝ) * (((coefficientGcd u * z j : ℤ)) : ℝ) := by rw [hzj]
        _ = (2 * coefficientGcd u : ℝ) * (z j : ℝ) := by
              push_cast
              ring
    have hden_ne : (2 * coefficientGcd u : ℝ) ≠ 0 := by positivity
    calc
      y j = p j + (z j : ℝ) := by simp [y]
      _ = p j + ((2 * coefficientGcd u : ℝ)⁻¹ * ((2 * coefficientGcd u : ℝ) * (z j : ℝ))) := by
            field_simp [hden_ne]
      _ = p j + ((2 * coefficientGcd u : ℝ)⁻¹ * (q j - p j)) := by rw [hdiff]
      _ = AffineMap.lineMap p q ((2 * coefficientGcd u : ℝ)⁻¹) j := by
            simp [AffineMap.lineMap_apply_module]
            ring
  have hy_intr : y ∈ intrinsicInterior ℝ (segment ℝ p q) := by
    rw [hy_line]
    simpa [p, q] using
      (triangleEdge_lineMap_mem_intrinsicInterior (t := t) (i := i) hr)
  have hy_ne_mid : y ≠ midpoint ℝ p q := by
    intro hy_mid
    have hu_nonzero_coord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hu_zero
      apply hu_nonzero
      ext j
      fin_cases j
      · simpa using not_or.mp hu_zero |>.1
      · simpa using not_or.mp hu_zero |>.2
    rcases hu_nonzero_coord with h0 | h1
    · have hzu : z 0 = u 0 := by
        rw [hmid_eq] at hy_mid
        have hcoord := congrFun hy_mid 0
        change p 0 + (z 0 : ℝ) = p 0 + (u 0 : ℝ) at hcoord
        exact_mod_cast add_left_cancel hcoord
      have hgu : coefficientGcd u * u 0 = u 0 := by
        calc
          coefficientGcd u * u 0 = coefficientGcd u * z 0 := by rw [hzu]
          _ = u 0 := (congrFun hu_div 0).symm
      have hmul : (coefficientGcd u - 1) * u 0 = 0 := by
        calc
          (coefficientGcd u - 1) * u 0 = coefficientGcd u * u 0 - u 0 := by ring
          _ = u 0 - u 0 := by rw [hgu]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hmul with hg_sub | hu0
      · exact hg_one (by linarith)
      · exact h0 hu0
    · have hzu : z 1 = u 1 := by
        rw [hmid_eq] at hy_mid
        have hcoord := congrFun hy_mid 1
        change p 1 + (z 1 : ℝ) = p 1 + (u 1 : ℝ) at hcoord
        exact_mod_cast add_left_cancel hcoord
      have hgu : coefficientGcd u * u 1 = u 1 := by
        calc
          coefficientGcd u * u 1 = coefficientGcd u * z 1 := by rw [hzu]
          _ = u 1 := (congrFun hu_div 1).symm
      have hmul : (coefficientGcd u - 1) * u 1 = 0 := by
        calc
          (coefficientGcd u - 1) * u 1 = coefficientGcd u * u 1 - u 1 := by ring
          _ = u 1 - u 1 := by rw [hgu]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hmul with hg_sub | hu1
      · exact hg_one (by linarith)
      · exact h1 hu1
  have hy_eq_x : y = x := huniq _ ⟨hy_intr, hy_int⟩
  exact hy_ne_mid (hy_eq_x.trans hmid_unique.symm)

/-- If both `![k, r]` and `![k - 1, r]` are primitive, then the shared
second coordinate must be odd. -/
private lemma odd_of_coprime_pair_and_coprime_successor_pair
    (k r : ℤ)
    (hkr : coefficientGcd ![k, r] = 1)
    (hk1r : coefficientGcd ![k - 1, r] = 1) :
    Odd r := by
  rcases Int.even_or_odd r with hr_even | hr_odd
  · rcases Int.even_or_odd k with hk_even | hk_odd
    · have htwo_dvd : (2 : ℤ) ∣ coefficientGcd ![k, r] := by
        apply two_dvd_coefficientGcd_of_even
        intro j
        fin_cases j
        · simpa using hk_even
        · simpa using hr_even
      rw [hkr] at htwo_dvd
      norm_num at htwo_dvd
    · rcases hk_odd with ⟨m, hm⟩
      have hk1_even : Even (k - 1) := by
        refine ⟨m, ?_⟩
        omega
      have htwo_dvd : (2 : ℤ) ∣ coefficientGcd ![k - 1, r] := by
        apply two_dvd_coefficientGcd_of_even
        intro j
        fin_cases j
        · simpa using hk1_even
        · simpa using hr_even
      rw [hk1r] at htwo_dvd
      norm_num at htwo_dvd
  · exact hr_odd

/-- Once an injective affine map sends the three vertices of a triangle
to `(0, 0)`, `(2, 0)`, and `(0, 2)` in order, its image of the closed triangle is the axis triangle.
-/
private lemma triangleImage_eq_axisTriangle_of_vertex_images
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)}
    (hf : Function.Injective f)
    (h0 : f (t.points 0) = (![0, 0] : (Fin 2 → ℝ)))
    (h1 : f (t.points 1) = (![2, 0] : (Fin 2 → ℝ)))
    (h2 : f (t.points 2) = (![0, 2] : (Fin 2 → ℝ))) :
    f '' t.closedInterior = axisTriangle := by
  -- Identify the image simplex by its three vertex images, then use the standard simplex image
  -- formula for closed interiors.
  have hmap : t.map f hf = axisSimplex := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun h0 0
    · exact congrFun h0 1
    · exact congrFun h1 0
    · exact congrFun h1 1
    · exact congrFun h2 0
    · exact congrFun h2 1
  calc
    f '' t.closedInterior = (t.map f hf).closedInterior := by
      symm
      simpa using (Affine.Simplex.closedInterior_map (s := t) (hf := hf))
    _ = axisTriangle := by
      rw [hmap]
      exact (show axisTriangle = axisSimplex.closedInterior from hasTriangleVertices_axisTriangle).symm

set_option maxHeartbeats 900000 in
/-- Let `T` be a maximal lattice-free triangle in `ℝ²` whose vertices are integral
and such that each facet contains exactly one integral point in its relative interior. Then there
exists an integral translation and a unimodular integer matrix sending `T` to the triangle with
vertices `(0, 0)`, `(2, 0)`, and `(0, 2)`. -/
theorem exists_unimodular_affine_image_eq_axisTriangle
    (T : Set (Fin 2 → ℝ))
    (hT_triangle : has_integral_triangle_vertices T)
    (hT_max : is_maximal_lattice_free T)
    (hT_facets : facets_have_unique_integer_point_in_intrinsicInterior T) :
    ∃ c : (Fin 2 → ℤ), ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit M.det ∧
        AffineMap.ofIntegerMatrix c M '' T = axisTriangle :=
by
  classical
  rcases hT_triangle with ⟨t, ht, hverts⟩
  let v0 : (Fin 2 → ℝ) := t.points 0
  let v1 : (Fin 2 → ℝ) := t.points 1
  let v2 : (Fin 2 → ℝ) := t.points 2
  have hedges :
      facet_has_unique_integer_point_in_intrinsicInterior (segment ℝ v0 v1) ∧
        facet_has_unique_integer_point_in_intrinsicInterior (segment ℝ v0 v2) ∧
          facet_has_unique_integer_point_in_intrinsicInterior (segment ℝ v1 v2) := by
    -- Freeze the three vertex-edge hypotheses once so the remaining arithmetic can stay on the
    -- explicit segment surface.
    simpa [v0, v1, v2] using triangleEdge_uniqueIntegerPoint ht hT_facets
  have hv0_int : v0 ∈ ℤ^2 := by simpa [v0] using hverts 0
  have hv1_int : v1 ∈ ℤ^2 := by simpa [v1] using hverts 1
  have hv2_int : v2 ∈ ℤ^2 := by simpa [v2] using hverts 2
  have hfree : is_lattice_free T := is_maximal_lattice_free.lattice_free hT_max
  have h01_half : ∃ u : (Fin 2 → ℤ), v1 - v0 = fun i ↦ (2 : ℝ) * (u i : ℝ) := by
    -- The first edge's unique intrinsic-interior lattice point is its midpoint, giving the first
    -- doubled integer half-edge used by the normalization route.
    exact exists_integerHalfEdge_of_unique_intrinsicInterior_integerPoint hv0_int hv1_int hedges.1
  have h02_half : ∃ u : (Fin 2 → ℤ), v2 - v0 = fun i ↦ (2 : ℝ) * (u i : ℝ) := by
    -- The same midpoint-reflection argument supplies the second adjacent doubled half-edge.
    exact exists_integerHalfEdge_of_unique_intrinsicInterior_integerPoint hv0_int hv2_int hedges.2.1
  have h12_half : ∃ u : (Fin 2 → ℤ), v2 - v1 = fun i ↦ (2 : ℝ) * (u i : ℝ) := by
    -- The opposite edge also has a doubled integer half-edge.
    exact exists_integerHalfEdge_of_unique_intrinsicInterior_integerPoint hv1_int hv2_int hedges.2.2
  rcases h01_half with ⟨u, hu⟩
  rcases h02_half with ⟨w, hw⟩
  rcases h12_half with ⟨s, hs⟩
  have hu_gcd : coefficientGcd u = 1 := by
    -- Upgrade the chosen base half-edge to a primitive vector before normalizing it.
    simpa [v0, v1] using
      (chosenHalfEdge_coefficientGcd_eq_one (t := t) (i := 2) hverts hu hedges.1)
  have hw_gcd : coefficientGcd w = 1 := by
    -- The second adjacent half-edge is primitive for the same unique-segment reason.
    simpa [v0, v2] using
      (chosenHalfEdge_coefficientGcd_eq_one (t := t) (i := 1) hverts hw hedges.2.1)
  have hs_gcd : coefficientGcd s = 1 := by
    simpa [v1, v2] using
      (chosenHalfEdge_coefficientGcd_eq_one (t := t) (i := 0) hverts hs hedges.2.2)
  rcases (mem_integerVectors_iff).1 hv0_int with ⟨z0, hz0⟩
  rcases (mem_integerVectors_iff).1 hv1_int with ⟨z1, hz1⟩
  rcases (mem_integerVectors_iff).1 hv2_int with ⟨z2, hz2⟩
  let b : (Fin 2 → ℤ) := z0 + 2 • u
  let c' : (Fin 2 → ℤ) := z0 + 2 • w
  have hz1_eq : z1 = b := by
    -- Compare the first doubled half-edge identity in integer coordinates.
    funext i
    have hi := congrFun hu i
    change v1 i - v0 i = 2 * (u i : ℝ) at hi
    rw [hz1, hz0] at hi
    simp only [Function.comp_apply] at hi
    have hi' : z1 i - z0 i = 2 * u i := by
      exact_mod_cast hi
    simp [b]
    omega
  have hz2_eq : z2 = c' := by
    -- The second doubled half-edge gives the same coordinate formula for `z2`.
    funext i
    have hi := congrFun hw i
    change v2 i - v0 i = 2 * (w i : ℝ) at hi
    rw [hz2, hz0] at hi
    simp only [Function.comp_apply] at hi
    have hi' : z2 i - z0 i = 2 * w i := by
      exact_mod_cast hi
    simp [c']
    omega
  let aSmall : (Fin 2 → ℤ) := z0
  let bSmall : (Fin 2 → ℤ) := z0 + u
  let cSmall : (Fin 2 → ℤ) := z0 + w
  let smallVerts : Fin 3 → (Fin 2 → ℝ) := ![
    (Int.cast ∘ aSmall : (Fin 2 → ℝ)),
    (Int.cast ∘ bSmall : (Fin 2 → ℝ)),
    (Int.cast ∘ cSmall : (Fin 2 → ℝ))]
  have hsmall_only :
      ∀ p : (Fin 2 → ℤ),
        (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ convexHull ℝ (Set.range smallVerts) →
          p = aSmall ∨ p = bSmall ∨ p = cSmall := by
    intro p hp
    let S : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := AffineMap.homothety (Int.cast ∘ z0 : (Fin 2 → ℝ)) (2 : ℝ)
    let q : (Fin 2 → ℤ) := fun i ↦ 2 * p i - z0 i
    have hqCast : (Int.cast ∘ q : (Fin 2 → ℝ)) = S (Int.cast ∘ p : (Fin 2 → ℝ)) := by
      -- Doubling the small triangle about `z0` sends an integral point `p` to the corresponding
      -- integral point `q` in the original triangle.
      funext i
      fin_cases i <;>
        simp [q, S, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module] <;> ring
    have hSsmall :
        S '' Set.range smallVerts = Set.range t.points := by
      -- The homothety doubles the half-edge triangle back to the original triangle vertices.
      rw [← Set.range_comp]
      apply congrArg Set.range
      funext i
      fin_cases i
      · change S (Int.cast ∘ aSmall) = v0
        rw [hz0]
        simp [S, aSmall]
      · change S (Int.cast ∘ bSmall) = v1
        rw [hz1, hz1_eq]
        ext j
        simp [S, bSmall, b, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
        <;> ring
      · change S (Int.cast ∘ cSmall) = v2
        rw [hz2, hz2_eq]
        ext j
        simp [S, cSmall, c', AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
        <;> ring
    have hqT : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ T := by
      -- Membership in the small convex hull transports to membership in the original triangle.
      have himage : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ S '' convexHull ℝ (Set.range smallVerts) :=
        ⟨Int.cast ∘ p, hp, rfl⟩
      rw [S.image_convexHull] at himage
      rw [ht, ← t.convexHull_eq_closedInterior]
      rwa [hSsmall] at himage
    have hqInt : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ ℤ^2 := by
      rw [← hqCast]
      exact (mem_integerVectors_iff).2 ⟨q, rfl⟩
    by_cases hp0 : p = aSmall
    · exact Or.inl hp0
    by_cases hp1 : p = bSmall
    · exact Or.inr (Or.inl hp1)
    by_cases hp2 : p = cSmall
    · exact Or.inr (Or.inr hp2)
    have hq_not_vertex : ∀ i : Fin 3, S (Int.cast ∘ p : (Fin 2 → ℝ)) ≠ t.points i := by
      -- A small-triangle nonvertex cannot double to an original-triangle vertex.
      intro i
      fin_cases i
      · intro hq0
        apply hp0
        funext j
        have hj := congrFun (hqCast.trans hq0) j
        change ((q j : ℤ) : ℝ) = v0 j at hj
        rw [hz0] at hj
        simp only [Function.comp_apply] at hj
        have hint : 2 * p j - z0 j = z0 j := by exact_mod_cast hj
        change p j = z0 j
        omega
      · intro hq1
        apply hp1
        funext j
        have hj := congrFun (hqCast.trans hq1) j
        change ((q j : ℤ) : ℝ) = v1 j at hj
        rw [hz1] at hj
        simp only [Function.comp_apply] at hj
        have hint : 2 * p j - z0 j = z1 j := by exact_mod_cast hj
        rw [hz1_eq] at hint
        change 2 * p j - z0 j = z0 j + 2 * u j at hint
        change p j = z0 j + u j
        omega
      · intro hq2
        apply hp2
        funext j
        have hj := congrFun (hqCast.trans hq2) j
        change ((q j : ℤ) : ℝ) = v2 j at hj
        rw [hz2] at hj
        simp only [Function.comp_apply] at hj
        have hint : 2 * p j - z0 j = z2 j := by exact_mod_cast hj
        rw [hz2_eq] at hint
        change 2 * p j - z0 j = z0 j + 2 * w j at hint
        change p j = z0 j + w j
        omega
    have hq_not_interior : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∉ t.interior := by
      -- Any interior lattice point of the original triangle contradicts lattice-freeness.
      intro hqInt'
      have hqInteriorT : S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ interior T := by
        rw [interior_eq_triangleInterior_of_has_triangle_vertices ht]
        exact hqInt'
      exact hfree.not_mem_interior hqInt hqInteriorT
    have hq_edge :
        ∃ i : Fin 3, S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ triangle_opposite_facet t i :=
      boundaryPoint_mem_someTriangleOppositeFacet ht hqT hq_not_interior
    rcases hq_edge with ⟨i, hqi⟩
    have hq_face :
        S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ (t.faceOpposite i).interior :=
      triangleOppositeFacet_nonvertex_mem_faceInterior hqi hq_not_vertex
    have hq_intr :
        S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (triangle_opposite_facet t i) := by
      rw [triangleOppositeFacet_intrinsicInterior_eq_faceInterior]
      exact hq_face
    exfalso
    fin_cases i
    · have hq_seg :
          S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (segment ℝ v1 v2) := by
        simpa [v1, v2, triangleOppositeFacet_eq_segment] using hq_intr
      have hmid_intr :
          (Int.cast ∘ (z0 + u + w) : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (segment ℝ v1 v2) := by
        have h := triangleEdge_lineMap_mem_intrinsicInterior (t := t) (i := 0) (r := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        change AffineMap.lineMap v1 v2 (1 / 2 : ℝ) ∈ intrinsicInterior ℝ (segment ℝ v1 v2) at h
        have he : AffineMap.lineMap v1 v2 (1 / 2 : ℝ) = (Int.cast ∘ (z0 + u + w) : (Fin 2 → ℝ)) := by
          rw [hz1, hz2, hz1_eq, hz2_eq]
          ext j
          simp [AffineMap.lineMap_apply_module, b, c', cSmall, bSmall] <;> ring
        rw [he] at h
        exact h
      have hmid_int : (Int.cast ∘ (z0 + u + w) : (Fin 2 → ℝ)) ∈ ℤ^2 := by
        exact (mem_integerVectors_iff).2 ⟨z0 + u + w, rfl⟩
      have hq_mid :
          S (Int.cast ∘ p : (Fin 2 → ℝ)) = (Int.cast ∘ (z0 + u + w) : (Fin 2 → ℝ)) := by
        rcases hedges.2.2 with ⟨x, hx, huniq⟩
        exact (huniq _ ⟨hq_seg, hqInt⟩).trans (huniq _ ⟨hmid_intr, hmid_int⟩).symm
      have hs_even : ∀ j : Fin 2, Even (s j) := by
        intro j
        have hj := congrFun (hqCast.trans hq_mid) j
        simp only [Function.comp_apply, q, bSmall, cSmall, Pi.add_apply] at hj
        refine ⟨p j - z0 j - u j, ?_⟩
        have hj' : 2 * p j - z0 j = z0 j + u j + w j := by
          exact_mod_cast hj
        have hdiff := congrFun hs j
        change v2 j - v1 j = 2 * (s j : ℝ) at hdiff
        rw [hz2, hz1, hz2_eq, hz1_eq] at hdiff
        simp [Function.comp_apply, b, c'] at hdiff
        have hsw : s j = w j - u j := by exact_mod_cast (show (s j : ℝ) = (w j : ℝ) - u j by linarith)
        omega
      have htwo := two_dvd_coefficientGcd_of_even s hs_even
      rw [hs_gcd] at htwo
      norm_num at htwo
    · have hq_seg :
          S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (segment ℝ v0 v2) := by
        simpa [v0, v2, triangleOppositeFacet_eq_segment] using hq_intr
      have hq_mid :
          S (Int.cast ∘ p : (Fin 2 → ℝ)) = (Int.cast ∘ cSmall : (Fin 2 → ℝ)) := by
        rcases hedges.2.1 with ⟨x, hx, huniq⟩
        have hmid_intr :
            (Int.cast ∘ cSmall : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (segment ℝ v0 v2) := by
          have h := triangleEdge_lineMap_mem_intrinsicInterior (t := t) (i := 1) (r := (1 / 2 : ℝ)) (by constructor <;> norm_num)
          change AffineMap.lineMap v0 v2 (1 / 2 : ℝ) ∈ intrinsicInterior ℝ (segment ℝ v0 v2) at h
          have he : AffineMap.lineMap v0 v2 (1 / 2 : ℝ) = (Int.cast ∘ cSmall : (Fin 2 → ℝ)) := by
            rw [hz0, hz2, hz2_eq]
            ext j
            simp [AffineMap.lineMap_apply_module, b, c', cSmall, bSmall] <;> ring
          rw [he] at h
          exact h
        have hmid_int : (Int.cast ∘ cSmall : (Fin 2 → ℝ)) ∈ ℤ^2 := by
          exact (mem_integerVectors_iff).2 ⟨cSmall, rfl⟩
        exact (huniq _ ⟨hq_seg, hqInt⟩).trans (huniq _ ⟨hmid_intr, hmid_int⟩).symm
      have hw_even : ∀ j : Fin 2, Even (w j) := by
        intro j
        have hj := congrFun (hqCast.trans hq_mid) j
        simp only [Function.comp_apply, q, bSmall, cSmall, Pi.add_apply] at hj
        refine ⟨p j - z0 j, ?_⟩
        have hj' : 2 * p j - z0 j = z0 j + w j := by
          exact_mod_cast hj
        omega
      have htwo := two_dvd_coefficientGcd_of_even w hw_even
      rw [hw_gcd] at htwo
      norm_num at htwo
    · have hq_seg :
          S (Int.cast ∘ p : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (segment ℝ v0 v1) := by
        simpa [v0, v1, triangleOppositeFacet_eq_segment, show (2 : Fin 3).succAbove 1 = 1 by decide] using hq_intr
      have hq_mid :
          S (Int.cast ∘ p : (Fin 2 → ℝ)) = (Int.cast ∘ bSmall : (Fin 2 → ℝ)) := by
        rcases hedges.1 with ⟨x, hx, huniq⟩
        have hmid_intr :
            (Int.cast ∘ bSmall : (Fin 2 → ℝ)) ∈ intrinsicInterior ℝ (segment ℝ v0 v1) := by
          have h := triangleEdge_lineMap_mem_intrinsicInterior (t := t) (i := 2) (r := (1 / 2 : ℝ)) (by constructor <;> norm_num)
          change AffineMap.lineMap v0 v1 (1 / 2 : ℝ) ∈ intrinsicInterior ℝ (segment ℝ v0 v1) at h
          have he : AffineMap.lineMap v0 v1 (1 / 2 : ℝ) = (Int.cast ∘ bSmall : (Fin 2 → ℝ)) := by
            rw [hz0, hz1, hz1_eq]
            ext j
            simp [AffineMap.lineMap_apply_module, b, c', cSmall, bSmall] <;> ring
          rw [he] at h
          exact h
        have hmid_int : (Int.cast ∘ bSmall : (Fin 2 → ℝ)) ∈ ℤ^2 := by
          exact (mem_integerVectors_iff).2 ⟨bSmall, rfl⟩
        exact (huniq _ ⟨hq_seg, hqInt⟩).trans (huniq _ ⟨hmid_intr, hmid_int⟩).symm
      have hu_even : ∀ j : Fin 2, Even (u j) := by
        intro j
        have hj := congrFun (hqCast.trans hq_mid) j
        simp only [Function.comp_apply, q, bSmall, cSmall, Pi.add_apply] at hj
        refine ⟨p j - z0 j, ?_⟩
        have hj' : 2 * p j - z0 j = z0 j + u j := by
          exact_mod_cast hj
        omega
      have htwo := two_dvd_coefficientGcd_of_even u hu_even
      rw [hu_gcd] at htwo
      norm_num at htwo
  have hsmall_det_ne :
      PlanarTriangle.det (Int.cast ∘ aSmall : (Fin 2 → ℝ)) (Int.cast ∘ bSmall : (Fin 2 → ℝ))
        (Int.cast ∘ cSmall : (Fin 2 → ℝ)) ≠ 0 := by
    -- The half-edge triangle is nondegenerate because doubling it recovers the original triangle.
    intro hzero
    have hbig_aff : AffineIndependent ℝ ![v0, v1, v2] := by
      have he : ![v0, v1, v2] = t.points := by funext i; fin_cases i <;> rfl
      rw [he]
      exact t.independent
    have hbig_not_collinear : ¬ Collinear ℝ ({v0, v1, v2} : Set (Fin 2 → ℝ)) :=
      (affineIndependent_iff_not_collinear_set).1 hbig_aff
    have hbig_det_ne : PlanarTriangle.det v0 v1 v2 ≠ 0 :=
      PlanarTriangle.det_ne_zero_of_not_collinear hbig_not_collinear
    have hbig_det :
        PlanarTriangle.det v0 v1 v2 =
          (4 : ℝ) * PlanarTriangle.det (Int.cast ∘ aSmall : (Fin 2 → ℝ))
            (Int.cast ∘ bSmall : (Fin 2 → ℝ)) (Int.cast ∘ cSmall : (Fin 2 → ℝ)) := by
      rw [hz0, hz1, hz2, hz1_eq, hz2_eq]
      simp [PlanarTriangle.det, aSmall, bSmall, cSmall, b, c']
      ring
    apply hbig_det_ne
    rw [hbig_det, hzero]
    ring
  have hdet_abs :
      |PlanarTriangle.det (Int.cast ∘ aSmall : (Fin 2 → ℝ)) (Int.cast ∘ bSmall : (Fin 2 → ℝ))
        (Int.cast ∘ cSmall : (Fin 2 → ℝ))| = 1 :=
    LatticeTriangle.abs_det_eq_one aSmall bSmall cSmall hsmall_det_ne hsmall_only
  let D : ℤ := u 0 * w 1 - u 1 * w 0
  have hDreal :
      ((D : ℤ) : ℝ) =
        PlanarTriangle.det (Int.cast ∘ aSmall : (Fin 2 → ℝ)) (Int.cast ∘ bSmall : (Fin 2 → ℝ))
          (Int.cast ∘ cSmall : (Fin 2 → ℝ)) := by
    -- On the half-edge triangle, the signed area is the determinant of the two primitive
    -- half-edge columns.
    simp [PlanarTriangle.det, D, aSmall, bSmall, cSmall] <;> push_cast <;> ring
  have hDabs : |(D : ℝ)| = 1 := by
    simpa [hDreal] using hdet_abs
  have hDne : D ≠ 0 := by
    intro hDzero
    simp [hDzero] at hDabs
  have hDlower : (-1 : ℤ) ≤ D := by
    have hAbsLe : |(D : ℝ)| ≤ 1 := by simpa [hDabs]
    exact_mod_cast (abs_le.mp hAbsLe).1
  have hDupper : D ≤ 1 := by
    have hAbsLe : |(D : ℝ)| ≤ 1 := by simpa [hDabs]
    exact_mod_cast (abs_le.mp hAbsLe).2
  have hDcases : D = 1 ∨ D = -1 := by
    interval_cases D <;> simp_all
  let M : Matrix (Fin 2) (Fin 2) ℤ := D • !![w 1, -w 0; -u 1, u 0]
  have hMu : M *ᵥ u = ![1, 0] := by
    -- The adjugate-style matrix sends the first primitive half-edge to the first basis vector.
    ext i
    fin_cases i
    · rcases hDcases with hD | hD <;> simp [M, hD, Matrix.mulVec, dotProduct] <;> dsimp [D] at hD <;> linarith
    · simp [M, Matrix.mulVec, dotProduct] <;> ring
  have hMw : M *ᵥ w = ![0, 1] := by
    -- The same matrix sends the second primitive half-edge to the second basis vector.
    ext i
    fin_cases i
    · simp [M, Matrix.mulVec, dotProduct] <;> ring
    · rcases hDcases with hD | hD <;> simp [M, hD, Matrix.mulVec, dotProduct] <;> dsimp [D] at hD <;> linarith
  have hMdet_eq : M.det = D := by
    -- The normalization matrix has determinant `D`, hence determinant `±1`.
    rw [Matrix.det_fin_two]
    change (D * w 1) * (D * u 0) - (D * -w 0) * (D * -u 1) = D
    calc
      _ = D * D * (u 0 * w 1 - u 1 * w 0) := by ring
      _ = D := by change D * D * D = D; rcases hDcases with h | h <;> rw [h] <;> norm_num
  have hMdet : IsUnit M.det := by
    rw [hMdet_eq]
    rcases hDcases with hD | hD <;> simp [hD]
  let c : (Fin 2 → ℤ) := fun i ↦ -(M *ᵥ z0) i
  have hfv0 : AffineMap.ofIntegerMatrix c M v0 = (![0, 0] : (Fin 2 → ℝ)) := by
    -- The chosen translation cancels the image of the base vertex.
    rw [hz0, AffineMap.ofIntegerMatrix_apply_intCast]
    have he : M *ᵥ z0 + c = 0 := add_neg_cancel _
    rw [he]
    ext i
    fin_cases i <;> simp
  have hfv1 : AffineMap.ofIntegerMatrix c M v1 = (![2, 0] : (Fin 2 → ℝ)) := by
    -- The first doubled half-edge maps to twice the horizontal basis vector.
    rw [hz1, hz1_eq, AffineMap.ofIntegerMatrix_apply_intCast]
    have he : M *ᵥ b + c = (2 : ℤ) • (![1, 0] : (Fin 2 → ℤ)) := by
      change M *ᵥ (z0 + (2 : ℤ) • u) + -(M *ᵥ z0) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMu]
      abel
    rw [he]
    ext i
    fin_cases i <;> norm_num [Function.comp_apply]
  have hfv2 : AffineMap.ofIntegerMatrix c M v2 = (![0, 2] : (Fin 2 → ℝ)) := by
    -- The second doubled half-edge maps to twice the vertical basis vector.
    rw [hz2, hz2_eq, AffineMap.ofIntegerMatrix_apply_intCast]
    have he : M *ᵥ c' + c = (2 : ℤ) • (![0, 1] : (Fin 2 → ℤ)) := by
      change M *ᵥ (z0 + (2 : ℤ) • w) + -(M *ᵥ z0) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMw]
      abel
    rw [he]
    ext i
    fin_cases i <;> norm_num [Function.comp_apply]
  let A : Matrix (Fin 2) (Fin 2) ℝ := (Int.castRingHom ℝ).mapMatrix M
  have hAunit : IsUnit A := by
    -- Over `ℝ`, unit determinant makes the cast matrix invertible.
    refine (Matrix.isUnit_iff_isUnit_det A).2 ?_
    have hmap : IsUnit ((Int.castRingHom ℝ) M.det) := hMdet.map (Int.castRingHom ℝ)
    rw [← RingHom.map_det]
    exact hmap
  have hlinear_inj : Function.Injective A.mulVec :=
    (Matrix.mulVec_injective_iff_isUnit).2 hAunit
  have hf : Function.Injective (AffineMap.ofIntegerMatrix c M) := by
    -- Injectivity of the affine map follows from injectivity of its linear part.
    intro x y h
    apply hlinear_inj
    rw [AffineMap.ofIntegerMatrix_apply_finTwo, AffineMap.ofIntegerMatrix_apply_finTwo] at h
    funext i
    have hi := add_right_cancel (congrFun h i)
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  refine ⟨c, M, hMdet, ?_⟩
  -- Once the three vertices match the standard model, the whole closed triangle matches as well.
  rw [ht]
  simpa [v0, v1, v2] using
    (triangleImage_eq_axisTriangle_of_vertex_images (t := t) hf hfv0 hfv1 hfv2)

end LatticeFreeTriangle
