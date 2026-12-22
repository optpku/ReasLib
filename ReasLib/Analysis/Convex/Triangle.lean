/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Facets and interior of a planar triangle

A planar triangle is the convex hull of three affinely independent vertices.
The facet opposite a vertex is the segment joining the other two. Each
nonvertex boundary point lies in the intrinsic interior of a unique facet,
where it has a strict segment parameter. Positive barycentric coordinates
give interior points of the triangle.

The module also gives midpoint constructions on the edges and in the
interior, and describes how reindexing the vertices transports the facets.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 6, Section 6.5.
-/

public section

open scoped BigOperators

/-- The three vertices of a planar triangle form an affine basis of the real coordinate plane. -/
abbrev triangleAffineBasis (t : Affine.Triangle ℝ (Fin 2 → ℝ)) : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) :=
  ⟨t.points, t.independent, Affine.Simplex.affineSpan_eq_top t (Module.finrank_fin_fun ℝ)⟩

/-- `has_triangle_vertices T t` means that the planar triangle `t` realizes the set `T` as its
convex hull. -/
@[expose] def has_triangle_vertices (T : Set (Fin 2 → ℝ)) (t : Affine.Triangle ℝ (Fin 2 → ℝ)) : Prop :=
  T = t.closedInterior

/-- A planar set is a triangle when it is the convex hull of three affinely independent vertices. -/
@[expose] def is_triangle (T : Set (Fin 2 → ℝ)) : Prop :=
  ∃ t : Affine.Triangle ℝ (Fin 2 → ℝ), has_triangle_vertices T t

/-- The facet opposite the vertex `t.points i` in the triangle `t`. -/
@[expose] def triangle_opposite_facet
    (t : Affine.Triangle ℝ (Fin 2 → ℝ))
    (i : Fin 3) : Set (Fin 2 → ℝ) :=
  (t.faceOpposite i).closedInterior

/-- The facet opposite a vertex of a planar triangle is the segment joining the other two
vertices. -/
lemma triangleOppositeFacet_eq_segment
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) (i : Fin 3) :
    triangle_opposite_facet t i =
      segment ℝ (t.points (Fin.succAbove i 0)) (t.points (Fin.succAbove i 1)) := by
  simp [triangle_opposite_facet, Affine.Simplex.closedInterior_eq_affineSegment,
    affineSegment_eq_segment, Affine.Simplex.faceOpposite_point_eq_point_succAbove]

/-- The closed convex hull realizing a planar triangle spans the ambient plane. -/
lemma triangleAffineSpan_eq_top_of_has_triangle_vertices
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t) :
    affineSpan ℝ T = ⊤ := by
  rcases ht with rfl
  -- The three triangle vertices already span the ambient plane, and they all lie in the closed
  -- triangle.
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have hspan : affineSpan ℝ (Set.range t.points) = ⊤ :=
    Affine.Simplex.affineSpan_eq_top t hrank
  have hsubset : Set.range t.points ⊆ t.closedInterior := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact t.point_mem_closedInterior i
  refine top_unique ?_
  simpa [hspan] using (affineSpan_mono ℝ hsubset)

/-- The edge opposite any vertex of a realized planar triangle is a facet of that triangle. -/
lemma triangleOppositeFacet_isFacetOf
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (i : Fin 3) :
    IsFacetOf T (triangle_opposite_facet t i) := by
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  let b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) :=
    ⟨t.points, t.independent, Affine.Simplex.affineSpan_eq_top t hrank⟩
  let l : StrongDual ℝ (Fin 2 → ℝ) :=
    ⟨-(b.coord i).linear, (-(b.coord i).linear).continuous_of_finiteDimensional⟩
  let x0 : Fin 2 → ℝ := t.points (Fin.succAbove i 0)
  have hcoord_sum : ∀ x : Fin 2 → ℝ, ∑ j, b.coord j x = 1 := by
    intro x
    simp [b]
  have hcoord_repr :
      ∀ x : Fin 2 → ℝ, Finset.univ.affineCombination ℝ t.points (fun j ↦ b.coord j x) = x := by
    intro x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (hcoord_sum x)]
    change ∑ j, b.coord j x • b j = x
    exact b.linear_combination_coord_eq_self x
  have hcoord_linear : ∀ x : Fin 2 → ℝ, b.coord i x = (b.coord i).linear x + b.coord i 0 := by
    intro x
    simpa using (b.coord i).map_vadd 0 x
  have hcoord_nonneg : ∀ {x : Fin 2 → ℝ} {j : Fin 3}, x ∈ T → 0 ≤ b.coord j x := by
    intro x j hx
    rw [ht] at hx
    rw [← hcoord_repr x] at hx
    exact ((t.affineCombination_mem_closedInterior_iff (hcoord_sum x)).mp hx j).1
  have hcoord_zero_of_face : ∀ {x : Fin 2 → ℝ}, x ∈ triangle_opposite_facet t i → b.coord i x = 0 := by
    intro x hx
    have hx' : x ∈ (t.faceOpposite i).closedInterior := by
      simpa [triangle_opposite_facet] using hx
    rw [Affine.Simplex.faceOpposite, ← hcoord_repr x] at hx'
    exact
      ((t.affineCombination_mem_closedInterior_face_iff_nonneg
          (fs := ({i}ᶜ : Finset (Fin 3)))
          (h := by simp [Finset.card_compl])
          (hw := hcoord_sum x)).mp hx').2 i (by simp)
  have hx0_face : x0 ∈ triangle_opposite_facet t i := by
    simp [triangle_opposite_facet, x0]
  have hface_subset : triangle_opposite_facet t i ⊆ T := by
    intro x hx
    rw [ht]
    exact t.closedInterior_faceOpposite_subset_closedInterior i
      (by simpa [triangle_opposite_facet] using hx)
  have h_exposed_eq : triangle_opposite_facet t i = l.toExposed T := by
    ext x
    constructor
    · intro hx
      refine ⟨hface_subset hx, ?_⟩
      intro y hy
      have hy_nonneg : 0 ≤ b.coord i y := hcoord_nonneg hy
      have hx_zero : b.coord i x = 0 := hcoord_zero_of_face hx
      change -(b.coord i).linear y ≤ -(b.coord i).linear x
      linarith [hcoord_linear x, hcoord_linear y]
    · intro hx
      have hx_nonneg : 0 ≤ b.coord i x := hcoord_nonneg hx.1
      have hx0_zero : b.coord i x0 = 0 := hcoord_zero_of_face hx0_face
      have hx_nonpos : b.coord i x ≤ 0 := by
        have hmax := hx.2 x0 (hface_subset hx0_face)
        change -(b.coord i).linear x0 ≤ -(b.coord i).linear x at hmax
        linarith [hcoord_linear x, hcoord_linear x0]
      have hx_zero : b.coord i x = 0 := le_antisymm hx_nonpos hx_nonneg
      rw [ht] at hx
      rw [triangle_opposite_facet, Affine.Simplex.faceOpposite, ← hcoord_repr x]
      refine
        (t.affineCombination_mem_closedInterior_face_iff_nonneg
          (fs := ({i}ᶜ : Finset (Fin 3)))
          (h := by simp [Finset.card_compl])
          (hw := hcoord_sum x)).mpr ?_
      refine ⟨?_, ?_⟩
      · intro j hj
        have hxT : x ∈ T := by
          rw [ht]
          exact hx.1
        exact hcoord_nonneg hxT
      · intro j hj
        have hj' : j = i := by simpa using hj
        simpa [hj'] using hx_zero
  have hface_nonempty : (triangle_opposite_facet t i).Nonempty := ⟨x0, hx0_face⟩
  have hface_dim :
      Module.finrank ℝ (affineSpan ℝ (triangle_opposite_facet t i)).direction = 1 := by
    have hface_aff :
        affineSpan ℝ (triangle_opposite_facet t i) =
          affineSpan ℝ (Set.range (t.faceOpposite i).points) := by
      apply le_antisymm
      · rw [triangle_opposite_facet]
        exact affineSpan_le.2 fun x hx ↦ (t.faceOpposite i).closedInterior_subset_affineSpan hx
      · refine affineSpan_mono ℝ ?_
        intro x hx
        rcases hx with ⟨j, rfl⟩
        exact (t.faceOpposite i).point_mem_closedInterior j
    rw [hface_aff, direction_affineSpan]
    have hcard :
        Module.finrank ℝ (vectorSpan ℝ (Set.range (t.faceOpposite i).points)) + 1 = 2 := by
      simpa using
        (AffineIndependent.finrank_vectorSpan_add_one
          (k := ℝ) (p := (t.faceOpposite i).points) (t.faceOpposite i).independent)
    omega
  have hT_dim :
      Module.finrank ℝ (affineSpan ℝ T).direction = 2 := by
    rw [triangleAffineSpan_eq_top_of_has_triangle_vertices ht]
    rw [AffineSubspace.direction_top]
    simp [hrank]
  -- Expose the opposite edge as the zero set of the omitted barycentric
  -- coordinate, then compute codimension from the 1-simplex face.
  refine (isFacetOf_iff).2 ⟨hface_nonempty, ?_, ?_⟩
  · rw [h_exposed_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  · rw [hface_dim, hT_dim]

/-- Each explicit opposite edge sits inside the realized triangle. -/
lemma triangleOppositeFacet_subset
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t)
    (i : Fin 3) :
    triangle_opposite_facet t i ⊆ T := by
  -- The opposite edge is a face of the simplex, so its closed interior lies in the whole triangle.
  intro x hx
  rw [ht]
  exact t.closedInterior_faceOpposite_subset_closedInterior i
    (by simpa [triangle_opposite_facet] using hx)

/-- A point on an explicit opposite edge has vanishing omitted
barycentric coordinate in the triangle affine basis. -/
private lemma triangleClosedInterior_zeroCoord_of_memOppositeFacet
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {i : Fin 3}
    (hx : x ∈ triangle_opposite_facet t i) :
    (triangleAffineBasis t).coord i x = 0 := by
  let b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) := triangleAffineBasis t
  -- Rewrite the point in barycentric coordinates and then invoke the standard face-opposite
  -- affine-span criterion.
  have hx_aff : x ∈ affineSpan ℝ (Set.range (t.faceOpposite i).points) := by
    exact (t.faceOpposite i).closedInterior_subset_affineSpan
      (by simpa [triangle_opposite_facet] using hx)
  have hrepr : Finset.univ.affineCombination ℝ t.points (fun j ↦ b.coord j x) = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
    change ∑ j, b.coord j x • b j = x
    exact b.linear_combination_coord_eq_self x
  have hx_aff' :
      Finset.univ.affineCombination ℝ t.points (fun j ↦ b.coord j x) ∈
        affineSpan ℝ (Set.range (t.faceOpposite i).points) := by
    simpa [hrepr] using hx_aff
  exact (t.affineCombination_mem_affineSpan_faceOpposite_iff
    (hw := b.sum_coord_apply_eq_one x)).mp hx_aff'

/-- If two barycentric coordinates vanish, the point is the remaining
triangle vertex. -/
private lemma triangleClosedInterior_twoZeroCoords_eq_vertex
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {i j : Fin 3}
    (hij : i ≠ j)
    (hi : (triangleAffineBasis t).coord i x = 0)
    (hj : (triangleAffineBasis t).coord j x = 0) :
    ∃ k : Fin 3, x = t.points k := by
  let b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) := triangleAffineBasis t
  have hsum : ∑ l, b.coord l x = 1 := b.sum_coord_apply_eq_one x
  -- Only after the coordinate normal form is exposed do the `Fin 3` cases
  -- collapse to the remaining basis vector.
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · have h2 : b.coord 2 x = 1 := by
      have hi' : b.coord 0 x = 0 := by simpa [b] using hi
      have hj' : b.coord 1 x = 0 := by simpa [b] using hj
      have hsum' : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
        have hsum'' := hsum
        rw [Fin.sum_univ_three] at hsum''
        exact hsum''
      linarith
    refine ⟨2, b.ext_elem ?_⟩
    intro l
    fin_cases l
    · have hi' : b.coord 0 x = 0 := by simpa [b] using hi
      change b.coord 0 x = b.coord 0 (b 2)
      simpa using hi'
    · have hj' : b.coord 1 x = 0 := by simpa [b] using hj
      change b.coord 1 x = b.coord 1 (b 2)
      simpa using hj'
    · change b.coord 2 x = b.coord 2 (b 2)
      simpa using h2
  · have h1 : b.coord 1 x = 1 := by
      have hi' : b.coord 0 x = 0 := by simpa [b] using hi
      have hj' : b.coord 2 x = 0 := by simpa [b] using hj
      have hsum' : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
        have hsum'' := hsum
        rw [Fin.sum_univ_three] at hsum''
        exact hsum''
      linarith
    refine ⟨1, b.ext_elem ?_⟩
    intro l
    fin_cases l
    · have hi' : b.coord 0 x = 0 := by simpa [b] using hi
      change b.coord 0 x = b.coord 0 (b 1)
      simpa using hi'
    · change b.coord 1 x = b.coord 1 (b 1)
      simpa using h1
    · have hj' : b.coord 2 x = 0 := by simpa [b] using hj
      change b.coord 2 x = b.coord 2 (b 1)
      simpa using hj'
  · have h2 : b.coord 2 x = 1 := by
      have hi' : b.coord 1 x = 0 := by simpa [b] using hi
      have hj' : b.coord 0 x = 0 := by simpa [b] using hj
      have hsum' : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
        have hsum'' := hsum
        rw [Fin.sum_univ_three] at hsum''
        exact hsum''
      linarith
    refine ⟨2, b.ext_elem ?_⟩
    intro l
    fin_cases l
    · have hj' : b.coord 0 x = 0 := by simpa [b] using hj
      change b.coord 0 x = b.coord 0 (b 2)
      simpa using hj'
    · have hi' : b.coord 1 x = 0 := by simpa [b] using hi
      change b.coord 1 x = b.coord 1 (b 2)
      simpa using hi'
    · change b.coord 2 x = b.coord 2 (b 2)
      simpa using h2
  · exact (hij rfl).elim
  · have h0 : b.coord 0 x = 1 := by
      have hi' : b.coord 1 x = 0 := by simpa [b] using hi
      have hj' : b.coord 2 x = 0 := by simpa [b] using hj
      have hsum' : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
        have hsum'' := hsum
        rw [Fin.sum_univ_three] at hsum''
        exact hsum''
      linarith
    refine ⟨0, b.ext_elem ?_⟩
    intro l
    fin_cases l
    · change b.coord 0 x = b.coord 0 (b 0)
      simpa using h0
    · have hi' : b.coord 1 x = 0 := by simpa [b] using hi
      change b.coord 1 x = b.coord 1 (b 0)
      simpa using hi'
    · have hj' : b.coord 2 x = 0 := by simpa [b] using hj
      change b.coord 2 x = b.coord 2 (b 0)
      simpa using hj'
  · have h1 : b.coord 1 x = 1 := by
      have hi' : b.coord 2 x = 0 := by simpa [b] using hi
      have hj' : b.coord 0 x = 0 := by simpa [b] using hj
      have hsum' : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
        have hsum'' := hsum
        rw [Fin.sum_univ_three] at hsum''
        exact hsum''
      linarith
    refine ⟨1, b.ext_elem ?_⟩
    intro l
    fin_cases l
    · have hj' : b.coord 0 x = 0 := by simpa [b] using hj
      change b.coord 0 x = b.coord 0 (b 1)
      simpa using hj'
    · change b.coord 1 x = b.coord 1 (b 1)
      simpa using h1
    · have hi' : b.coord 2 x = 0 := by simpa [b] using hi
      change b.coord 2 x = b.coord 2 (b 1)
      simpa using hi'
  · have h0 : b.coord 0 x = 1 := by
      have hi' : b.coord 2 x = 0 := by simpa [b] using hi
      have hj' : b.coord 1 x = 0 := by simpa [b] using hj
      have hsum' : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
        have hsum'' := hsum
        rw [Fin.sum_univ_three] at hsum''
        exact hsum''
      linarith
    refine ⟨0, b.ext_elem ?_⟩
    intro l
    fin_cases l
    · change b.coord 0 x = b.coord 0 (b 0)
      simpa using h0
    · have hj' : b.coord 1 x = 0 := by simpa [b] using hj
      change b.coord 1 x = b.coord 1 (b 0)
      simpa using hj'
    · have hi' : b.coord 2 x = 0 := by simpa [b] using hi
      change b.coord 2 x = b.coord 2 (b 0)
      simpa using hi'
  · exact (hij rfl).elim

/-- A point lying on two distinct explicit opposite edges must be one of
the triangle vertices. -/
private lemma boundaryPoint_mem_twoTriangleOppositeFacets_imp_vertex
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {i j : Fin 3}
    (hxi : x ∈ triangle_opposite_facet t i)
    (hxj : x ∈ triangle_opposite_facet t j)
    (hij : i ≠ j) :
    ∃ k : Fin 3, x = t.points k := by
  -- Convert each edge membership to a zero barycentric coordinate, then the
  -- remaining coordinate must be `1`.
  have hi : (triangleAffineBasis t).coord i x = 0 :=
    triangleClosedInterior_zeroCoord_of_memOppositeFacet hxi
  have hj : (triangleAffineBasis t).coord j x = 0 :=
    triangleClosedInterior_zeroCoord_of_memOppositeFacet hxj
  exact triangleClosedInterior_twoZeroCoords_eq_vertex hij hi hj

/-- A point in the realized triangle but outside its simplex interior belongs to an opposite edge. -/
lemma boundaryPoint_mem_someTriangleOppositeFacet
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (ht : has_triangle_vertices T t)
    (hxT : x ∈ T)
    (hx_boundary : x ∉ t.interior) :
    ∃ i : Fin 3, x ∈ triangle_opposite_facet t i := by
  -- Rewrite the realized triangle to the simplex model and use the boundary decomposition.
  have hx_closed : x ∈ t.closedInterior := by
    rwa [ht] at hxT
  have hx_surface : x ∈ t.closedInterior \ t.interior := ⟨hx_closed, hx_boundary⟩
  rw [Affine.Simplex.closedInterior_sdiff_interior] at hx_surface
  exact Set.mem_iUnion.mp hx_surface

/-- A boundary point of the realized triangle that is not a vertex lies
on exactly one explicit opposite edge. -/
lemma boundaryPoint_liesInUniqueOppositeFacet
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (ht : has_triangle_vertices T t)
    (hxT : x ∈ T)
    (hx_boundary : x ∉ t.interior)
    (hx_not_vertex : ∀ i : Fin 3, x ≠ t.points i) :
    ∃! i : Fin 3, x ∈ triangle_opposite_facet t i := by
  rcases boundaryPoint_mem_someTriangleOppositeFacet ht hxT hx_boundary with ⟨i, hxi⟩
  refine ⟨i, hxi, ?_⟩
  intro j hxj
  -- A second distinct opposite edge would force the point to be a vertex, contradicting the
  -- nonvertex hypothesis.
  by_contra hji
  have hij : i ≠ j := fun hij_eq ↦ hji hij_eq.symm
  rcases boundaryPoint_mem_twoTriangleOppositeFacets_imp_vertex hxi hxj hij with ⟨k, hk⟩
  exact hx_not_vertex k hk

/-- A nonvertex point on an explicit opposite edge lies in the
1-simplex interior of that edge. -/
lemma triangleOppositeFacet_nonvertex_mem_faceInterior
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {x : Fin 2 → ℝ}
    (hx : x ∈ triangle_opposite_facet t i)
    (hx_not_vertex : ∀ j : Fin 3, x ≠ t.points j) :
    x ∈ (t.faceOpposite i).interior := by
  -- First upgrade closed-edge membership to `Wbtw`, then use the nonvertex
  -- hypotheses to strengthen it to `Sbtw` on the 1-simplex endpoints.
  have hx_wbtw :
      Wbtw ℝ ((t.faceOpposite i).points 0) x ((t.faceOpposite i).points 1) := by
    simpa [triangle_opposite_facet] using
      (Affine.Simplex.mem_closedInterior_iff_wbtw (s := t.faceOpposite i) (p := x)).1 hx
  have hx_ne_left : x ≠ (t.faceOpposite i).points 0 := by
    simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using
      hx_not_vertex (Fin.succAbove i 0)
  have hx_ne_right : x ≠ (t.faceOpposite i).points 1 := by
    simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using
      hx_not_vertex (Fin.succAbove i 1)
  have hx_sbtw :
      Sbtw ℝ ((t.faceOpposite i).points 0) x ((t.faceOpposite i).points 1) :=
    ⟨hx_wbtw, hx_ne_left, hx_ne_right⟩
  simpa using
    (Affine.Simplex.mem_interior_iff_sbtw (s := t.faceOpposite i) (p := x)).2 hx_sbtw

/-- The intrinsic interior of an
opposite edge is the ordinary simplex interior of that edge. -/
lemma triangleOppositeFacet_intrinsicInterior_eq_faceInterior
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) (i : Fin 3) :
    intrinsicInterior ℝ (triangle_opposite_facet t i) = (t.faceOpposite i).interior := by
  let s : Affine.Simplex ℝ (Fin 2 → ℝ) 1 := t.faceOpposite i
  let S : AffineSubspace ℝ (Fin 2 → ℝ) := affineSpan ℝ (triangle_opposite_facet t i)
  have hvertices_subset : Set.range s.points ⊆ s.closedInterior := by
    intro x hx
    rcases hx with ⟨j, rfl⟩
    exact s.point_mem_closedInterior j
  have hS_eq : S = affineSpan ℝ s.closedInterior := by
    simp [S, s, triangle_opposite_facet]
  have hpoints : affineSpan ℝ (Set.range s.points) ≤ S := by
    rw [hS_eq]
    exact affineSpan_mono ℝ hvertices_subset
  -- Local instance justification (proof-local temporary data): The edge endpoint supplies the affine-span torsor witness needed to restrict the simplex.
  let : Nonempty S := Nonempty.map (AffineSubspace.inclusion hpoints) inferInstance
  let sr : Affine.Simplex ℝ S 1 := s.restrict S hpoints
  have hclosed : sr.closedInterior = S.subtype ⁻¹' s.closedInterior := by
    simpa [sr] using s.closedInterior_restrict hpoints
  have hinterior : sr.interior = S.subtype ⁻¹' s.interior := by
    simpa [sr] using s.interior_restrict hpoints
  have hinterior_closed : interior sr.closedInterior = sr.interior := by
    let e : S ≃ᵃⁱ[ℝ] S.direction := AffineIsometryEquiv.constVSub ℝ (sr.points 0)
    let sv : Affine.Simplex ℝ S.direction 1 := sr.map e.toAffineMap e.injective
    have hSdim : Module.finrank ℝ S.direction = 1 := by
      have hedge_dim := (triangleOppositeFacet_isFacetOf
        (T := t.closedInterior) (t := t) rfl i).2.2
      have htriangle_dim :
          Module.finrank ℝ (affineSpan ℝ t.closedInterior).direction = 2 := by
        rw [triangleAffineSpan_eq_top_of_has_triangle_vertices (T := t.closedInterior) rfl]
        rw [AffineSubspace.direction_top]
        simp
      rw [htriangle_dim] at hedge_dim
      have hedge_dim' : Module.finrank ℝ S.direction + 1 = 2 := by
        simpa [S] using hedge_dim
      omega
    have hspanv : affineSpan ℝ (Set.range sv.points) = ⊤ := by
      exact Affine.Simplex.affineSpan_eq_top sv hSdim
    let b : AffineBasis (Fin 2) ℝ S.direction := ⟨sv.points, sv.independent, hspanv⟩
    have hbInterior :
        interior (convexHull ℝ (Set.range sv.points)) =
          {y | ∀ j, 0 < b.coord j y} := by
      have hb := b.interior_convexHull
      change interior (convexHull ℝ (Set.range sv.points)) =
        {y | ∀ j, 0 < b.coord j y} at hb
      exact hb
    have hvectorInterior : interior sv.closedInterior = sv.interior := by
      rw [← sv.convexHull_eq_closedInterior, hbInterior]
      ext y
      constructor
      · intro hy
        have hsum : ∑ j, b.coord j y = 1 := b.sum_coord_apply_eq_one y
        have hweights : ∀ j, b.coord j y ∈ Set.Ioo (0 : ℝ) 1 := by
          intro j
          constructor
          · exact hy j
          · fin_cases j
            · have hother : 0 < b.coord 1 y := hy 1
              rw [Fin.sum_univ_two] at hsum
              have hself : 0 < b.coord 0 y := hy 0
              have hlt : b.coord 0 y < 1 := by linarith
              simpa using hlt
            · have hother : 0 < b.coord 0 y := hy 0
              rw [Fin.sum_univ_two] at hsum
              have hself : 0 < b.coord 1 y := hy 1
              have hlt : b.coord 1 y < 1 := by linarith
              simpa using hlt
        have hrepr : Finset.univ.affineCombination ℝ sv.points (fun j ↦ b.coord j y) = y := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
          change ∑ j, b.coord j y • b j = y
          exact b.linear_combination_coord_eq_self y
        rw [← hrepr]
        exact (sv.affineCombination_mem_interior_iff hsum).2 hweights
      · intro hy
        rcases hy with ⟨w, hw, hwIoo, rfl⟩
        intro j
        change 0 < b.coord j (Finset.univ.affineCombination ℝ b w)
        rw [b.coord_apply_combination_of_mem (Finset.mem_univ j) hw]
        exact (hwIoo j).1
    have hmapClosed : sv.closedInterior = e '' sr.closedInterior := by
      simpa only [sv, AffineEquiv.coe_coe, AffineIsometryEquiv.coe_toAffineEquiv] using
        sr.closedInterior_map (f := e.toAffineMap) e.injective
    have hmapInterior : sv.interior = e '' sr.interior := by
      simpa only [sv, AffineEquiv.coe_coe, AffineIsometryEquiv.coe_toAffineEquiv] using
        sr.interior_map (f := e.toAffineMap) e.injective
    apply e.injective.image_injective
    calc
      e '' interior sr.closedInterior = interior (e '' sr.closedInterior) := by
        simpa only [AffineIsometryEquiv.coe_toHomeomorph] using
          e.toHomeomorph.image_interior sr.closedInterior
      _ = interior sv.closedInterior := by rw [hmapClosed]
      _ = sv.interior := hvectorInterior
      _ = e '' sr.interior := hmapInterior
  have hfacet_closed : triangle_opposite_facet t i = s.closedInterior := by
    simp [s, triangle_opposite_facet]
  have hpreimage : S.subtype ⁻¹' triangle_opposite_facet t i = sr.closedInterior := by
    calc
      S.subtype ⁻¹' triangle_opposite_facet t i = S.subtype ⁻¹' s.closedInterior := by
        rw [hfacet_closed]
      _ = sr.closedInterior := hclosed.symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyS : y ∈ interior (S.subtype ⁻¹' triangle_opposite_facet t i) := by
      simpa [S] using hy
    rw [hpreimage] at hyS
    rw [hinterior_closed] at hyS
    have hy_preimage : y ∈ S.subtype ⁻¹' s.interior := by
      rw [← hinterior]
      exact hyS
    simpa [S, s] using hy_preimage
  · intro hx
    refine ⟨⟨x, subset_affineSpan ℝ _ ?_⟩, ?_, rfl⟩
    · exact s.interior_subset_closedInterior hx
    · have hxS :
          (⟨x, subset_affineSpan ℝ _ (s.interior_subset_closedInterior hx)⟩ : S) ∈
            interior (S.subtype ⁻¹' triangle_opposite_facet t i) := by
        rw [hpreimage, hinterior_closed, hinterior]
        exact hx
      simpa [S] using hxS

/-- A nonvertex point on an explicit opposite edge lies in the
intrinsic interior of that edge. -/
lemma triangleOppositeFacet_nonvertex_mem_intrinsicInterior
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {x : Fin 2 → ℝ}
    (hx : x ∈ triangle_opposite_facet t i)
    (hx_not_vertex : ∀ j : Fin 3, x ≠ t.points j) :
    x ∈ intrinsicInterior ℝ (triangle_opposite_facet t i) := by
  -- The edge-interface lemma hides the affine-span restriction and leaves the already proved
  -- one-simplex interior fact as the only geometric obligation.
  rw [triangleOppositeFacet_intrinsicInterior_eq_faceInterior]
  exact triangleOppositeFacet_nonvertex_mem_faceInterior hx hx_not_vertex

/-- The simplex interior of a
realized triangle is its ambient topological interior. -/
lemma interior_eq_triangleInterior_of_has_triangle_vertices
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t) :
    interior T = t.interior := by
  let b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) := triangleAffineBasis t
  have hbInterior :
      interior (convexHull ℝ (Set.range t.points)) =
        {x | ∀ j, 0 < b.coord j x} := by
    have hb := b.interior_convexHull
    change interior (convexHull ℝ (Set.range t.points)) =
      {x | ∀ j, 0 < b.coord j x} at hb
    exact hb
  rw [ht, ← t.convexHull_eq_closedInterior, hbInterior]
  ext x
  constructor
  · intro hx
    have hsum : ∑ j, b.coord j x = 1 := b.sum_coord_apply_eq_one x
    have hweights : ∀ j, b.coord j x ∈ Set.Ioo (0 : ℝ) 1 := by
      intro j
      constructor
      · exact hx j
      · fin_cases j
        · have hother : 0 < b.coord 1 x := hx 1
          have hother' : 0 < b.coord 2 x := hx 2
          rw [Fin.sum_univ_three] at hsum
          have hself : 0 < b.coord 0 x := hx 0
          have hlt : b.coord 0 x < 1 := by linarith
          simpa using hlt
        · have hother : 0 < b.coord 0 x := hx 0
          have hother' : 0 < b.coord 2 x := hx 2
          rw [Fin.sum_univ_three] at hsum
          have hself : 0 < b.coord 1 x := hx 1
          have hlt : b.coord 1 x < 1 := by linarith
          simpa using hlt
        · have hother : 0 < b.coord 0 x := hx 0
          have hother' : 0 < b.coord 1 x := hx 1
          rw [Fin.sum_univ_three] at hsum
          have hself : 0 < b.coord 2 x := hx 2
          have hlt : b.coord 2 x < 1 := by linarith
          simpa using hlt
    have hrepr : Finset.univ.affineCombination ℝ t.points (fun j ↦ b.coord j x) = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      change ∑ j, b.coord j x • b j = x
      exact b.linear_combination_coord_eq_self x
    rw [← hrepr]
    exact (t.affineCombination_mem_interior_iff hsum).2 hweights
  · intro hx
    rcases hx with ⟨w, hw, hwIoo, rfl⟩
    intro j
    change 0 < b.coord j (Finset.univ.affineCombination ℝ b w)
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ j) hw]
    exact (hwIoo j).1

/-- Distinct omitted vertices
determine distinct opposite edges. -/
lemma triangleOppositeFacet_injective
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) :
    Function.Injective (triangle_opposite_facet t) := by
  intro i j hij
  by_contra hne
  have hmemj : t.points i ∈ triangle_opposite_facet t j := by
    simpa [triangle_opposite_facet] using
      (t.point_mem_closedInterior_faceOpposite_iff (i := j) (j := i)).2 hne
  have hnotmemi : t.points i ∉ triangle_opposite_facet t i := by
    simp [triangle_opposite_facet]
  rw [← hij] at hmemj
  exact hnotmemi hmemj

/-- A relative-interior point of an opposite edge has a strict line parameter between the two
retained vertices. -/
lemma triangleOppositeFacet_point_eq_lineMap
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {x : Fin 2 → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (triangle_opposite_facet t i)) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      x = AffineMap.lineMap (t.points (Fin.succAbove i 0))
        (t.points (Fin.succAbove i 1)) r := by
  -- Pass through the one-simplex interface and then read strict betweenness as a line parameter.
  rw [triangleOppositeFacet_intrinsicInterior_eq_faceInterior] at hx
  have hsbtw := (Affine.Simplex.mem_interior_iff_sbtw.mp hx)
  rw [sbtw_iff_mem_image_Ioo_and_ne] at hsbtw
  rcases hsbtw.1 with ⟨r, hr, hrx⟩
  refine ⟨r, hr, ?_⟩
  simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using hrx.symm

/-- A strict line parameter between
the two retained vertices gives an intrinsic point of the opposite edge. -/
lemma triangleOppositeFacet_lineMap_mem_intrinsicInterior
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap (t.points (Fin.succAbove i 0))
        (t.points (Fin.succAbove i 1)) r ∈
      intrinsicInterior ℝ (triangle_opposite_facet t i) := by
  rw [triangleOppositeFacet_intrinsicInterior_eq_faceInterior]
  rw [Affine.Simplex.mem_interior_iff_sbtw, sbtw_iff_mem_image_Ioo_and_ne]
  refine ⟨⟨r, hr, ?_⟩, ?_⟩
  · simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  · exact (t.faceOpposite i).independent.injective.ne (by decide)

/-- Positive barycentric weights
summing to one determine a point in the interior of a triangle. -/
lemma triangleAffineCombination_mem_interior_of_pos
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) {w : Fin 3 → ℝ}
    (hsum : ∑ i, w i = 1) (hpos : ∀ i, 0 < w i) :
    Finset.univ.affineCombination ℝ t.points w ∈ t.interior := by
  have hweights : ∀ i, w i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    constructor
    · exact hpos i
    · fin_cases i
      · have h1 := hpos 1
        have h2 := hpos 2
        rw [Fin.sum_univ_three] at hsum
        change w 0 < 1
        linarith
      · have h0 := hpos 0
        have h2 := hpos 2
        rw [Fin.sum_univ_three] at hsum
        change w 1 < 1
        linarith
      · have h0 := hpos 0
        have h1 := hpos 1
        rw [Fin.sum_univ_three] at hsum
        change w 2 < 1
        linarith
  exact (t.affineCombination_mem_interior_iff hsum).2 hweights

/-- The midpoint of a vertex and an
intrinsic point of its opposite edge lies in the triangle interior. -/
lemma triangleMidpoint_vertex_oppositeFacet_mem_interior
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {x : Fin 2 → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (triangle_opposite_facet t i)) :
    midpoint ℝ (t.points i) x ∈ t.interior := by
  rcases triangleOppositeFacet_point_eq_lineMap hx with ⟨r, hr, rfl⟩
  -- There are only three choices of omitted vertex; in each case the midpoint has three strictly
  -- positive barycentric weights.
  fin_cases i
  · let w : Fin 3 → ℝ := ![(1 : ℝ) / 2, (1 - r) / 2, r / 2]
    have hsum : ∑ j, w j = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hpos : ∀ j, 0 < w j := by
      intro j
      fin_cases j <;> simp [w] <;> linarith [hr.1, hr.2]
    have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
    have heq :
        midpoint ℝ (t.points 0)
            (AffineMap.lineMap (t.points 1) (t.points 2) r) =
          Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [w, Fin.sum_univ_three, midpoint, AffineMap.lineMap_apply_module]
      ring
    exact heq.symm ▸ hmem
  · let w : Fin 3 → ℝ := ![(1 - r) / 2, (1 : ℝ) / 2, r / 2]
    have hsum : ∑ j, w j = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hpos : ∀ j, 0 < w j := by
      intro j
      fin_cases j <;> simp [w] <;> linarith [hr.1, hr.2]
    have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
    have heq :
        midpoint ℝ (t.points 1)
            (AffineMap.lineMap (t.points 0) (t.points 2) r) =
          Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [w, Fin.sum_univ_three, midpoint, AffineMap.lineMap_apply_module]
      ring
    exact heq.symm ▸ hmem
  · let w : Fin 3 → ℝ := ![(1 - r) / 2, r / 2, (1 : ℝ) / 2]
    have hsum : ∑ j, w j = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hpos : ∀ j, 0 < w j := by
      intro j
      fin_cases j <;> simp [w] <;> linarith [hr.1, hr.2]
    have hmem := triangleAffineCombination_mem_interior_of_pos t hsum hpos
    have heq :
        midpoint ℝ (t.points 2)
            (AffineMap.lineMap (t.points 0) (t.points 1) r) =
          Finset.univ.affineCombination ℝ t.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext k
      simp [w, Fin.sum_univ_three, midpoint, AffineMap.lineMap_apply_module]
      ring
    exact heq.symm ▸ hmem

/-- The midpoint of either endpoint
of an opposite edge with an intrinsic point remains intrinsic to that edge and differs from the
original intrinsic point. -/
lemma triangleMidpoint_edgeEndpoint_mem_intrinsicInterior_ne
    {t : Affine.Triangle ℝ (Fin 2 → ℝ)} {i : Fin 3} {x : Fin 2 → ℝ} (j : Fin 2)
    (hx : x ∈ intrinsicInterior ℝ (triangle_opposite_facet t i)) :
    midpoint ℝ (t.points (Fin.succAbove i j)) x ∈
        intrinsicInterior ℝ (triangle_opposite_facet t i) ∧
      midpoint ℝ (t.points (Fin.succAbove i j)) x ≠ x := by
  rcases triangleOppositeFacet_point_eq_lineMap hx with ⟨r, hr, hxline⟩
  rw [triangleOppositeFacet_intrinsicInterior_eq_faceInterior]
  rw [Affine.Simplex.mem_interior_iff_sbtw, sbtw_iff_mem_image_Ioo_and_ne]
  have hendpoints :
      (t.faceOpposite i).points 0 ≠ (t.faceOpposite i).points 1 :=
    (t.faceOpposite i).independent.injective.ne (by decide)
  fin_cases j
  · have hparameter : r / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [hr.1, hr.2]
    have hmidline :
        AffineMap.lineMap (t.points (Fin.succAbove i 0))
            (t.points (Fin.succAbove i 1)) (r / 2) =
          midpoint ℝ (t.points (Fin.succAbove i 0)) x := by
      rw [hxline]
      ext k
      simp [midpoint, AffineMap.lineMap_apply_module]
      ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨r / 2, hparameter, ?_⟩
      simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using hmidline
    · exact hendpoints
    · intro heq
      have hlineeq :
          AffineMap.lineMap (t.points (Fin.succAbove i 0))
              (t.points (Fin.succAbove i 1)) (r / 2) =
            AffineMap.lineMap (t.points (Fin.succAbove i 0))
              (t.points (Fin.succAbove i 1)) r :=
        hmidline.trans (heq.trans hxline)
      have hparam := (AffineMap.lineMap_injective ℝ
        (by simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using hendpoints)) hlineeq
      linarith [hr.1]
  · have hparameter : (1 + r) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [hr.1, hr.2]
    have hmidline :
        AffineMap.lineMap (t.points (Fin.succAbove i 0))
            (t.points (Fin.succAbove i 1)) ((1 + r) / 2) =
          midpoint ℝ (t.points (Fin.succAbove i 1)) x := by
      rw [hxline]
      ext k
      simp [midpoint, AffineMap.lineMap_apply_module]
      ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨(1 + r) / 2, hparameter, ?_⟩
      simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using hmidline
    · exact hendpoints
    · intro heq
      have hlineeq :
          AffineMap.lineMap (t.points (Fin.succAbove i 0))
              (t.points (Fin.succAbove i 1)) ((1 + r) / 2) =
            AffineMap.lineMap (t.points (Fin.succAbove i 0))
              (t.points (Fin.succAbove i 1)) r :=
        hmidline.trans (heq.trans hxline)
      have hparam := (AffineMap.lineMap_injective ℝ
        (by simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using hendpoints)) hlineeq
      linarith [hr.2]

/-- Reindexing a triangle carries
an opposite edge to the edge opposite the corresponding original vertex. -/
lemma triangleOppositeFacet_reindex
    (t : Affine.Triangle ℝ (Fin 2 → ℝ)) (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    triangle_opposite_facet (t.reindex e) i =
      triangle_opposite_facet t (e.symm i) := by
  -- Both closed edges are convex hulls of the same reindexed pair of vertices.
  unfold triangle_opposite_facet
  rw [← ((t.reindex e).faceOpposite i).convexHull_eq_closedInterior]
  rw [← (t.faceOpposite (e.symm i)).convexHull_eq_closedInterior]
  rw [Affine.Simplex.range_faceOpposite_reindex]

/-- Reindexing preserves a
triangle realization of a set. -/
lemma hasTriangleVertices_reindex
    {T : Set (Fin 2 → ℝ)} {t : Affine.Triangle ℝ (Fin 2 → ℝ)}
    (ht : has_triangle_vertices T t) (e : Fin 3 ≃ Fin 3) :
    has_triangle_vertices T (t.reindex e) := by
  -- The closed simplex depends only on the vertex set, not on its enumeration.
  simpa [has_triangle_vertices] using ht
