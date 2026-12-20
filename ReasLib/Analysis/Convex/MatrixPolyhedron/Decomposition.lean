/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinimalFace
import ReasLib.Analysis.Convex.MatrixPolyhedron.ExtremeGenerators
import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage
import ReasLib.Analysis.Convex.RecessionCone.QuotientFace
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyhedron decomposition from face representatives

A nonempty polyhedron is the sum of a convex hull, a conic hull, and
its lineality space. The convex generators can be chosen from the
minimal faces. The conic generators are chosen outside lineality from
exposed recession faces of dimension one greater than the lineality
dimension. Projecting along lineality reduces the construction to
vertices and extreme rays of a pointed polyhedron.

Conversely, a representation of this form forces the convex generators
to meet every minimal face. When the recession cone has the corresponding
conic representation with a pointed generating cone, each of the
specified recession faces contains a generator's full ray outside
lineality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.12.
-/

public section

open scoped Pointwise BigOperators

namespace PolyhedronDecomposition

variable {n : ℕ}

/-- The dimension of the lineality submodule of `P`. -/
noncomputable abbrev linealityRank (P : Set (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (linealitySubmodule ℝ P)

/-- A set `X` meets every minimal face of `P`. -/
@[expose] def MeetsEveryMinimalFace (P X : Set (Fin n → ℝ)) : Prop :=
  ∀ F : Set (Fin n → ℝ), IsMinimalFaceOf ℝ P F → ∃ x, x ∈ X ∧ x ∈ F

/-- A set `X` meets every nonempty exposed face of `P` whose affine-span direction has the same
dimension as the lineality space of `P`. -/
@[expose] def MeetsEveryLinealityDimensionFace (P X : Set (Fin n → ℝ)) : Prop :=
  ∀ F : Set (Fin n → ℝ),
    IsExposed ℝ P F →
    F.Nonempty →
    Module.finrank ℝ (affineSpan ℝ F).direction = linealityRank P →
    ∃ x, x ∈ X ∧ x ∈ F

/-- A set `Y` meets every exposed face of `recessionCone ℝ P` whose affine-span direction has
dimension `linealityRank P + 1`, with the chosen generator lying outside `linealitySpace ℝ P`. -/
@[expose] def MeetsEveryLinealitySuccDimensionRecessionFace (P Y : Set (Fin n → ℝ)) : Prop :=
  ∀ R : Set (Fin n → ℝ),
    IsExposed ℝ (recessionCone ℝ P) R →
    Module.finrank ℝ (affineSpan ℝ R).direction = linealityRank P + 1 →
    ∃ y, y ∈ Y ∧ y ∈ R ∧ y ∉ linealitySpace ℝ P

/-- Every exposed face of the recession cone whose affine-span direction has dimension
`linealityRank P + 1` contains the full ray of some generator in `Y` outside the lineality
space of `P`. -/
@[expose] def ContainsGeneratorRayInEveryLinealitySuccDimensionRecessionFace
    (P Y : Set (Fin n → ℝ)) : Prop :=
  ∀ R : Set (Fin n → ℝ),
    IsExposed ℝ (recessionCone ℝ P) R →
    Module.finrank ℝ (affineSpan ℝ R).direction = linealityRank P + 1 →
    ∃ y, y ∈ Y ∧ y ∉ linealitySpace ℝ P ∧ Conic.ray ℝ y ⊆ R

/-- Once `X ⊆ P` and every `Y`-generator is a recession direction of `P`,
the Minkowski sum of the convex hull of `X`, the conic hull of `Y`, and the lineality space
of `P` stays inside `P`. -/
lemma convexHull_add_cone_add_lineality_subset
    (P X Y : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (hX_subset : X ⊆ P)
    (hY_subset : Y ⊆ recessionCone ℝ P) :
    convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P ⊆ P := by
  have hconvexHull_subset : convexHull ℝ X ⊆ P :=
    convexHull_min hX_subset hP_convex
  have hcone_subset : Conic.cone ℝ Y ⊆ recessionCone ℝ P := by
    intro r hr
    rcases Conic.mem_cone_iff.mp hr with ⟨q, rays, hrays, hcomb⟩
    -- Every conic combination of recession directions is still a recession direction.
    change r ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ))
    exact Conic.PointedCone.conicCombination_mem (fun j ↦ hY_subset (hrays j)) hcomb
  intro x hx
  rcases Set.mem_add.mp hx with ⟨u, hu, l, hl, rfl⟩
  rcases Set.mem_add.mp hu with ⟨y, hy, z, hz, rfl⟩
  have hyP : y ∈ P := hconvexHull_subset hy
  have hz_rec : z ∈ recessionCone ℝ P := hcone_subset hz
  have hl_rec : l ∈ recessionCone ℝ P := by
    -- A lineality direction is, in particular, a recession direction.
    rw [mem_linealitySpace_iff] at hl
    rw [mem_recessionCone_iff]
    intro x hx a ha
    exact hl hx a
  have hzl_rec : z + l ∈ recessionCone ℝ P := by
    -- The recession cone is closed under addition via its canonical pointed-cone owner.
    change z + l ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ))
    exact add_mem hz_rec hl_rec
  have hyzl : y + (1 : ℝ) • (z + l) ∈ P :=
    (mem_recessionCone_iff.mp hzl_rec) hyP 1 (by positivity)
  simpa [add_assoc, add_left_comm, add_comm] using hyzl

/-- A decomposition `P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P`
already forces every generator from `X` to belong to `P`. -/
lemma generators_subset_of_repr
    (P X Y : Set (Fin n → ℝ))
    (h_repr : P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P) :
    X ⊆ P := by
  intro x hxX
  -- Keep the cone and lineality parts at zero to place each generator directly in the sum.
  rw [h_repr]
  refine Set.mem_add.mpr ?_
  refine ⟨x, ?_, 0, zero_mem_linealitySpace, ?_⟩
  · refine Set.mem_add.mpr ?_
    refine ⟨x, subset_convexHull ℝ X hxX, 0, Conic.cone_zero_mem, ?_⟩
    simp
  · simp

/-- If each listed vertex belongs to the sum of the convex hull of `X` and the lineality
space of `P`, then so does the convex hull of the listed vertices. -/
lemma convexHull_range_subset_hull_add_lineality
    (P X : Set (Fin n → ℝ))
    {p : ℕ}
    (vertices : Fin p → Fin n → ℝ)
    (hvertices :
      ∀ i : Fin p, vertices i ∈ convexHull ℝ X + linealitySpace ℝ P) :
    convexHull ℝ (Set.range vertices) ⊆ convexHull ℝ X + linealitySpace ℝ P := by
  have hsubset :
      Set.range vertices ⊆ convexHull ℝ X + linealitySpace ℝ P := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact hvertices i
  -- Once each listed vertex is in the target convex set, `convexHull_min` promotes the whole
  -- finite hull.
  refine convexHull_min hsubset ?_
  exact (convex_convexHull ℝ X).add (by
    simpa [coe_linealitySubmodule] using (linealitySubmodule ℝ P).convex)

/-- If `X` meets all the minimal faces of a nonempty polyhedron and `Y` meets all the
exposed recession faces of dimension one above lineality away from lineality, the lineality
quotient image is contained in the sum of the convex hull of the images of `X` and the conic
hull of the images of `Y`. -/
private lemma quotientImage_subset_hull_add_cone
    (P X Y : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty)
    (hX_subset : X ⊆ P)
    (hY_subset : Y ⊆ recessionCone ℝ P)
    (hX_minimal : PolyhedronDecomposition.MeetsEveryMinimalFace P X)
    (hY_recession : PolyhedronDecomposition.MeetsEveryLinealitySuccDimensionRecessionFace P Y) :
    linealityQuotientCoordinateMap P '' P ⊆
      convexHull ℝ (linealityQuotientCoordinateMap P '' X) +
        Conic.cone ℝ (linealityQuotientCoordinateMap P '' Y) := by
  let π := linealityQuotientCoordinateMap P
  let Q : Set (Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ) := π '' P
  have hQ_nonempty : Q.Nonempty := hP_nonempty.image π
  have hQ_polyhedron : is_polyhedron Q :=
    linearImage_isPolyhedron_of_polyhedron π P hP_polyhedron
  have hQ_recession : recessionCone ℝ Q = π '' recessionCone ℝ P :=
    recessionCone_linearImage_eq_image_recessionCone_of_polyhedron
      π P hP_polyhedron hP_nonempty
  have hImage_pointed : is_pointed ℝ (π '' recessionCone ℝ P) :=
    linealityQuotientCoordinateImage_recessionCone_pointed P
  have hQ_pointed : is_pointed ℝ Q := by
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace] at hImage_pointed ⊢
    intro d hd
    apply hImage_pointed d
    rw [← hQ_recession, linealitySpace_recessionCone_eq]
    exact hd
  have hImage_polyhedral : is_polyhedral_cone (π '' recessionCone ℝ P) := by
    have hrec_polyhedral :=
      recessionCone_isPolyhedral_of_polyhedron_nonempty Q hQ_polyhedron hQ_nonempty
    rwa [hQ_recession] at hrec_polyhedral
  have hQ_decomposition :=
    pointedPolyhedron_subset_convexHull_extremePoints_add_cone_extremeRays
      Q hQ_nonempty hQ_polyhedron hQ_pointed
  have hvertices_covered : Q.extremePoints ℝ ⊆ π '' X := by
    intro q hq
    let F : Set (Fin n → ℝ) := P ∩ π ⁻¹' ({q} : Set _)
    have hF_minimal : IsMinimalFaceOf ℝ P F :=
      linealityQuotientExtremePointFiber_isMinimalFace P hq
    obtain ⟨x, hxX, hxF⟩ := hX_minimal F hF_minimal
    refine ⟨x, hxX, ?_⟩
    simpa [F, π] using hxF.2
  have hrays_covered :
      {d | IsExtremeRayOfCone (recessionCone ℝ Q) d} ⊆ Conic.cone ℝ (π '' Y) := by
    intro d hd
    have hdImage : IsExtremeRayOfCone (π '' recessionCone ℝ P) d := by
      rwa [← hQ_recession]
    have hfiber :=
      linealityQuotientExtremeRayFiber_isExposed_finrank
        P hImage_polyhedral hImage_pointed hdImage
    obtain ⟨y, hyY, hyFiber, hy_not_lineality⟩ :=
      hY_recession (recessionCone ℝ P ∩ π ⁻¹' Conic.ray ℝ d) hfiber.1 hfiber.2
    have hy_ray : π y ∈ Conic.ray ℝ d := hyFiber.2
    rcases Conic.mem_ray_iff.mp hy_ray with ⟨μ, hμ_nonneg, hπy⟩
    have hμ_pos : 0 < μ := by
      apply lt_of_le_of_ne hμ_nonneg
      intro hμ_zero
      have hπy_zero : π y = 0 := by simpa only [← hμ_zero, zero_smul] using hπy
      apply hy_not_lineality
      apply mem_linealitySubmodule_iff.mp
      rw [← linealityQuotientCoordinateMap_ker P, LinearMap.mem_ker]
      exact hπy_zero
    have hπy_cone : π y ∈ Conic.cone ℝ (π '' Y) :=
      Conic.subset_cone (R := ℝ) (π '' Y) ⟨y, hyY, rfl⟩
    have hscaled : μ⁻¹ • π y ∈ Conic.cone ℝ (π '' Y) :=
      Conic.cone_smul_mem hπy_cone (inv_nonneg.mpr hμ_pos.le)
    have hd_eq : μ⁻¹ • π y = d := by
      rw [hπy, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
    rwa [hd_eq] at hscaled
  intro q hq
  rcases hQ_decomposition hq with ⟨u, hu, v, hv, huv⟩
  refine Set.mem_add.mpr ⟨u, ?_, v, ?_, huv⟩
  · exact (convexHull_mono hvertices_covered) hu
  · exact (Conic.cone_min hrays_covered) hv

/-- A nonempty polyhedron is the sum of the convex hull of `X`, the conic hull of `Y`, and
its lineality space if `X` lies in the polyhedron and meets every minimal face and `Y` lies
in the recession cone and meets every exposed recession face of dimension one above lineality
at a point outside lineality. -/
theorem eq_hull_add_cone_add_lineality_of_coverage
    (P X Y : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty)
    (hX_subset : X ⊆ P)
    (hY_subset : Y ⊆ recessionCone ℝ P)
    (hX_minimal : PolyhedronDecomposition.MeetsEveryMinimalFace P X)
    (hY_recession : PolyhedronDecomposition.MeetsEveryLinealitySuccDimensionRecessionFace P Y) :
    P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P := by
  rcases is_polyhedron_iff.mp hP_polyhedron with ⟨m, A, b, rfl⟩
  apply Set.Subset.antisymm
  · intro x hx
    let π := linealityQuotientCoordinateMap (primal_feasible_region A b)
    have hx_quotient :
        π x ∈ convexHull ℝ (π '' X) + Conic.cone ℝ (π '' Y) := by
      -- Decompose the image of the point in the pointed lineality quotient.
      exact
        quotientImage_subset_hull_add_cone
          (primal_feasible_region A b) X Y (is_polyhedron_iff.mpr ⟨m, A, b, rfl⟩)
          hP_nonempty hX_subset hY_subset hX_minimal hY_recession ⟨x, hx, rfl⟩
    rcases Set.mem_add.mp hx_quotient with ⟨u, hu, v, hv, huv⟩
    have hv_image :
        v ∈ π '' recessionCone ℝ (primal_feasible_region A b) := by
      -- Every quotient cone witness comes from an actual recession direction because `Y` already
      -- lies in the recession cone.
      exact
        mem_linealityQuotientCoordinateImage_recessionCone_of_mem_coneImage
          (primal_feasible_region A b) Y hY_subset hv
    rcases hv_image with ⟨d, hd_rec, hd_map⟩
    have hxd_map : π (x - d) ∈ convexHull ℝ (π '' X) := by
      -- Removing the lifted recession witness leaves the quotient convex witness.
      have hmap_eq : π (x - d) = u := by
        calc
          π (x - d) = π x - π d := by simp [π]
          _ = (u + v) - v := by rw [← huv, hd_map]
          _ = u := by abel
      simpa [hmap_eq] using hu
    have hxd_mem :
        x - d ∈ convexHull ℝ X + linealitySpace ℝ (primal_feasible_region A b) := by
      -- Pull the quotient convex witness back through the quotient kernel.
      exact
        mem_convexHull_add_lineality_of_quotient_mem
          (primal_feasible_region A b) X hxd_map
    have hd_mem :
        d ∈ Conic.cone ℝ Y + linealitySpace ℝ (primal_feasible_region A b) := by
      -- Pull the quotient cone witness back through the same kernel description.
      have hd_map_cone :
          linealityQuotientCoordinateMap (primal_feasible_region A b) d ∈
            Conic.cone ℝ (linealityQuotientCoordinateMap (primal_feasible_region A b) '' Y) := by
        rw [hd_map]
        exact hv
      exact
        mem_cone_add_lineality_of_quotient_mem
          (primal_feasible_region A b) Y hd_rec hd_map_cone
    rcases Set.mem_add.mp hxd_mem with ⟨c, hc_hull, l₁, hl₁, hxd_eq⟩
    rcases Set.mem_add.mp hd_mem with ⟨k, hk_cone, l₂, hl₂, hd_eq⟩
    have hl_add : l₁ + l₂ ∈ linealitySpace ℝ (primal_feasible_region A b) := by
      rw [← mem_linealitySubmodule_iff] at hl₁ hl₂ ⊢
      exact add_mem hl₁ hl₂
    refine Set.mem_add.mpr ?_
    refine ⟨c + k, Set.mem_add.mpr ⟨c, hc_hull, k, hk_cone, rfl⟩, l₁ + l₂, hl_add, ?_⟩
    calc
      (c + k) + (l₁ + l₂) = (c + l₁) + (k + l₂) := by abel
      _ = (x - d) + d := by rw [← hxd_eq, ← hd_eq]
      _ = x := by abel
  · -- The listed generators already lie in the polyhedron and its recession cone.
    exact
      convexHull_add_cone_add_lineality_subset
        (primal_feasible_region A b) X Y (convex_primal_feasible_region A b) hX_subset hY_subset

/-- If `P ⊆ ℝ^n` is a nonempty
polyhedron, every minimal face of `P` appears among the finite family `minimalFaces`, every
exposed face of `recessionCone ℝ P` of dimension
`PolyhedronDecomposition.linealityRank P + 1` appears among the finite family
`recessionFaces`, each `minimalFaces i` is itself a minimal face of `P`, each `recessionFaces i`
is itself an exposed face of `recessionCone ℝ P` of that dimension, and `v i`, `r i` are chosen
representatives with
`v i ∈ minimalFaces i` and `r i ∈ recessionFaces i \ linealitySpace ℝ P`, then
`P = conv({v i}) + cone({r i}) + lin(P)`. -/
theorem eq_hull_add_cone_add_lineality_of_faces
    (p q : ℕ)
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty)
    (minimalFaces : Fin p → Set (Fin n → ℝ))
    (recessionFaces : Fin q → Set (Fin n → ℝ))
    (v : Fin p → Fin n → ℝ)
    (r : Fin q → Fin n → ℝ)
    (h_minimalFaces_face : ∀ i : Fin p, IsMinimalFaceOf ℝ P (minimalFaces i))
    (h_minimalFaces_cover :
      ∀ F : Set (Fin n → ℝ), IsMinimalFaceOf ℝ P F → ∃ i : Fin p, minimalFaces i = F)
    (h_recessionFaces_face : ∀ i : Fin q, IsExposed ℝ (recessionCone ℝ P) (recessionFaces i))
    (h_recessionFaces_dim :
      ∀ i : Fin q,
        Module.finrank ℝ (affineSpan ℝ (recessionFaces i)).direction =
          PolyhedronDecomposition.linealityRank P + 1)
    (h_recessionFaces_cover :
      ∀ R : Set (Fin n → ℝ),
        IsExposed ℝ (recessionCone ℝ P) R →
        Module.finrank ℝ (affineSpan ℝ R).direction =
          PolyhedronDecomposition.linealityRank P + 1 →
          ∃ i : Fin q, recessionFaces i = R)
    (hv : ∀ i : Fin p, v i ∈ minimalFaces i)
    (hr : ∀ i : Fin q, r i ∈ recessionFaces i)
    (hr_not_mem_lineality : ∀ i : Fin q, r i ∉ linealitySpace ℝ P) :
    P = convexHull ℝ (Set.range v) + Conic.cone ℝ (Set.range r) + linealitySpace ℝ P := by
  -- Convert the finite indexed face data into the set-level incidence predicates expected by the
  -- generator-based decomposition theorem.
  refine eq_hull_add_cone_add_lineality_of_coverage
    P (Set.range v) (Set.range r) hP_polyhedron hP_nonempty ?_ ?_ ?_ ?_
  · intro x hx
    rcases hx with ⟨i, rfl⟩
    have hsubset : minimalFaces i ⊆ P :=
      (h_minimalFaces_face i).subset
    exact hsubset (hv i)
  · intro y hy
    rcases hy with ⟨i, rfl⟩
    exact (h_recessionFaces_face i).subset (hr i)
  · intro F hF_minimal
    -- Cover the given minimal face by one of the listed family members and choose its generator.
    rcases h_minimalFaces_cover F hF_minimal with ⟨i, rfl⟩
    refine ⟨v i, ?_, hv i⟩
    exact ⟨i, rfl⟩
  · intro R hR_exposed hR_dim
    -- Cover the given recession face by one of the listed family members and choose its
    -- generator outside the lineality space.
    rcases h_recessionFaces_cover R hR_exposed hR_dim with ⟨i, rfl⟩
    refine ⟨r i, ?_, hr i, hr_not_mem_lineality i⟩
    exact ⟨i, rfl⟩

/-- A representation `P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P`
exhibits `P` as a sum of convex sets, hence `P` is convex. -/
lemma convex_of_repr
    (P X Y : Set (Fin n → ℝ))
    (h_repr : P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P) :
    Convex ℝ P := by
  -- The three source pieces are convex, so their Minkowski sum is convex as well.
  rw [h_repr]
  exact ((convex_convexHull ℝ X).add (Conic.cone_convex (R := ℝ) Y)).add <| by
    simpa [coe_linealitySubmodule] using (linealitySubmodule ℝ P).convex

/-- The entire conic hull of `Y` in a representation
`P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P` lies in the recession cone of `P`. -/
lemma cone_subset_recessionCone_of_repr
    (P X Y : Set (Fin n → ℝ))
    (h_repr : P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P) :
    Conic.cone ℝ Y ⊆ recessionCone ℝ P := by
  intro r hr
  rcases Conic.mem_cone_iff.mp hr with ⟨q, rays, hrays, hcomb⟩
  -- It suffices to show that every listed generator is a recession direction of `P`.
  change r ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ))
  refine Conic.PointedCone.conicCombination_mem ?_ hcomb
  intro j
  change rays j ∈ recessionCone ℝ P
  rw [mem_recessionCone_iff]
  intro x hx a ha
  rw [h_repr] at hx ⊢
  rcases Set.mem_add.mp hx with ⟨u, hu, l, hl, rfl⟩
  rcases Set.mem_add.mp hu with ⟨x₀, hx₀, z, hz, rfl⟩
  have hj_cone : rays j ∈ Conic.cone ℝ Y := Conic.subset_cone Y (hrays j)
  have hay_cone : a • rays j ∈ Conic.cone ℝ Y := Conic.cone_smul_mem hj_cone ha
  have hza_cone : z + a • rays j ∈ Conic.cone ℝ Y := add_mem hz hay_cone
  -- Keep the convex-hull and lineality parts fixed and absorb the extra ray into the cone part.
  refine Set.mem_add.mpr ?_
  refine ⟨x₀ + (z + a • rays j), Set.mem_add.mpr ⟨x₀, hx₀, z + a • rays j, hza_cone, rfl⟩,
    l, hl, ?_⟩
  abel

/-- From a representation
`P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P`, any point of a minimal face of `P` can be
normalized back to the convex-hull summand while staying in that minimal face. -/
private lemma exists_hull_mem_minimalFace_of_repr
    (P X Y F : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (h_repr : P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P)
    (hF_minimal : IsMinimalFaceOf ℝ P F)
    {z : Fin n → ℝ}
    (hzF : z ∈ F) :
    ∃ q, q ∈ convexHull ℝ X ∧ q ∈ F := by
  rcases is_polyhedron_iff.mp hP_polyhedron with ⟨m, A, b, rfl⟩
  have hP_convex :
      Convex ℝ (primal_feasible_region A b) :=
    convex_of_repr _ _ _ h_repr
  have hX_subset :
      X ⊆ primal_feasible_region A b :=
    generators_subset_of_repr _ _ _ h_repr
  have hconv_subset :
      convexHull ℝ X ⊆ primal_feasible_region A b :=
    convexHull_min hX_subset hP_convex
  have hcone_subset :
      Conic.cone ℝ Y ⊆ recessionCone ℝ (primal_feasible_region A b) :=
    cone_subset_recessionCone_of_repr _ _ _ h_repr
  have hzP : z ∈ primal_feasible_region A b := by
    have hsubset : F ⊆ primal_feasible_region A b :=
      hF_minimal.isExtreme.subset
    exact hsubset hzF
  change z ∈ primal_feasible_region A b at hzP
  rw [h_repr] at hzP
  rcases Set.mem_add.mp hzP with ⟨u, hu, l, hl, rfl⟩
  rcases Set.mem_add.mp hu with ⟨q, hq_hull, c, hc_cone, rfl⟩
  have hqP : q ∈ primal_feasible_region A b :=
    hconv_subset hq_hull
  have hq_plus_lP : q + l ∈ primal_feasible_region A b := by
    -- A lineality direction translates every feasible point in both directions.
    rw [mem_linealitySpace_iff] at hl
    simpa using hl hqP (1 : ℝ)
  have hc_rec : c ∈ recessionCone ℝ (primal_feasible_region A b) :=
    hcone_subset hc_cone
  have hq_plus_l_plus_two_cP : q + l + (2 : ℝ) • c ∈ primal_feasible_region A b := by
    -- Once the base point is feasible, adding a nonnegative multiple of the recession direction
    -- stays feasible.
    exact (mem_recessionCone_iff.mp hc_rec) hq_plus_lP 2 (by positivity)
  have hmidpoint :
      q + c + l ∈ openSegment ℝ (q + l) (q + l + (2 : ℝ) • c) := by
    -- The original point is the midpoint of two translates along the recession direction.
    have hcenter : q + l + c = q + c + l := by abel
    have hleft : (q + l + c) - c = q + l := by abel
    have hright : (q + l + c) + c = q + l + (2 : ℝ) • c := by
      rw [two_smul]
      abel
    have hsegment := mem_openSegment_sub_add (𝕜 := ℝ) (q + l + c) c
    rw [hleft, hright, hcenter] at hsegment
    exact hsegment
  have hq_plus_lF : q + l ∈ F :=
    hF_minimal.isExtreme.left_mem_of_mem_openSegment hq_plus_lP hq_plus_l_plus_two_cP hzF hmidpoint
  have hq_plus_two_lP : q + (2 : ℝ) • l ∈ primal_feasible_region A b := by
    -- The same lineality direction also keeps the second endpoint feasible.
    rw [mem_linealitySpace_iff] at hl
    exact hl hqP 2
  have hlineality_midpoint :
      q + l ∈ openSegment ℝ q (q + (2 : ℝ) • l) := by
    -- A second midpoint step removes the remaining lineality translation.
    have hleft : q + l - l = q := by abel
    have hright : (q + l) + l = q + (2 : ℝ) • l := by
      rw [two_smul]
      abel
    simpa only [hleft, hright] using mem_openSegment_sub_add (𝕜 := ℝ) (q + l) l
  have hqF : q ∈ F :=
    hF_minimal.isExtreme.left_mem_of_mem_openSegment hqP hq_plus_two_lP hq_plus_lF
      hlineality_midpoint
  exact ⟨q, hq_hull, hqF⟩

/-- If an extreme face `F` of `P` contains a point of `convexHull ℝ X`
and `X ⊆ P`, then some actual generator from `X` already lies in `F`. -/
private lemma exists_generator_mem_extremeFace
    (P X F : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (hX_subset : X ⊆ P)
    (hF_extreme : IsExtreme ℝ P F)
    {q : Fin n → ℝ}
    (hq_hull : q ∈ convexHull ℝ X)
    (hqF : q ∈ F) :
    ∃ x, x ∈ X ∧ x ∈ F := by
  by_contra hNo
  have hX_subset_diff : X ⊆ P \ F := by
    intro x hxX
    refine ⟨hX_subset hxX, ?_⟩
    intro hxF
    exact hNo ⟨x, hxX, hxF⟩
  have hdiff_convex : Convex ℝ (P \ F) :=
    hF_extreme.convex_sdiff hP_convex
  have hq_diff : q ∈ P \ F :=
    convexHull_min hX_subset_diff hdiff_convex hq_hull
  exact hq_diff.2 hqF

/-- A cone point on an exposed face of `recessionCone ℝ P` that is outside
the ambient lineality space forces one actual generator from `Y` onto the same face and outside
lineality. -/
private lemma exists_nonlineal_generator_mem_recessionFace
    (P Y R : Set (Fin n → ℝ))
    (hY_subset : Y ⊆ recessionCone ℝ P)
    (hR_exposed : IsExposed ℝ (recessionCone ℝ P) R)
    {c : Fin n → ℝ}
    (hc_cone : c ∈ Conic.cone ℝ Y)
    (hcR : c ∈ R)
    (hc_not_lineality : c ∉ linealitySpace ℝ P) :
    ∃ y, y ∈ Y ∧ y ∈ R ∧ y ∉ linealitySpace ℝ P := by
  obtain ⟨l, rfl⟩ := hR_exposed ⟨c, hcR⟩
  rcases Conic.mem_cone_iff.mp hc_cone with ⟨q, rays, hrays, hcomb⟩
  rcases hcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
  have hc_rec : c ∈ recessionCone ℝ P := hcR.1
  have hmax : ∀ z ∈ recessionCone ℝ P, l z ≤ l c := hcR.2
  have hlc_nonneg : 0 ≤ l c := by
    simpa using hmax 0 zero_mem_recessionCone
  have hdouble : (2 : ℝ) * l c ≤ l c := by
    have hdouble' : l ((2 : ℝ) • c) ≤ l c :=
      hmax ((2 : ℝ) • c) (smul_mem_recessionCone hc_rec (by positivity))
    simpa [map_smul, mul_comm, mul_left_comm, mul_assoc] using hdouble'
  have hlc_nonpos : l c ≤ 0 := by
    calc
      l c = (2 : ℝ) * l c - l c := by ring
      _ ≤ 0 := sub_nonpos.mpr hdouble
  have hlc_zero : l c = 0 := le_antisymm hlc_nonpos hlc_nonneg
  have hterms_nonpos : ∀ j : Fin q, coeff j * l (rays j) ≤ 0 := by
    intro j
    have hray_le : l (rays j) ≤ l c := hmax (rays j) (hY_subset (hrays j))
    rw [hlc_zero] at hray_le
    exact mul_nonpos_of_nonneg_of_nonpos (hcoeff_nonneg j) hray_le
  have hsum_zero : ∑ j : Fin q, coeff j * l (rays j) = 0 := by
    -- Applying the exposing functional to the conic combination witnesses that the weighted sum
    -- of all generator values is zero.
    have happly := congrArg l hsum
    simpa [map_sum, map_smul, hlc_zero, mul_comm, mul_left_comm, mul_assoc] using happly.symm
  have hterm_zero :
      ∀ j : Fin q, coeff j * l (rays j) = 0 := by
    intro j
    exact
      (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ hterms_nonpos i)).mp hsum_zero j
        (Finset.mem_univ j)
  have hface_of_pos :
      ∀ j : Fin q,
        0 < coeff j →
          rays j ∈ {x : Fin n → ℝ | x ∈ recessionCone ℝ P ∧ ∀ y ∈ recessionCone ℝ P, l y ≤ l x} := by
    intro j hj
    have hlj_zero : l (rays j) = 0 := by
      exact (mul_eq_zero.mp (hterm_zero j)).resolve_left (ne_of_gt hj)
    refine ⟨hY_subset (hrays j), ?_⟩
    intro z hz
    calc
      l z ≤ l c := hmax z hz
      _ = 0 := hlc_zero
      _ = l (rays j) := hlj_zero.symm
  have hpositive_nonlineality :
      ∃ j : Fin q, 0 < coeff j ∧ rays j ∉ linealitySpace ℝ P := by
    by_contra hnone
    have hterm_lineality : ∀ j : Fin q, coeff j • rays j ∈ linealitySubmodule ℝ P := by
      intro j
      by_cases hj0 : coeff j = 0
      · simp [hj0]
      · have hjpos : 0 < coeff j := lt_of_le_of_ne (hcoeff_nonneg j) (Ne.symm hj0)
        have hray_lineality : rays j ∈ linealitySpace ℝ P := by
          by_contra hray_not_lineality
          exact hnone ⟨j, hjpos, hray_not_lineality⟩
        have hray_submodule : rays j ∈ linealitySubmodule ℝ P := by
          rw [mem_linealitySubmodule_iff]
          exact hray_lineality
        exact (linealitySubmodule ℝ P).smul_mem (coeff j) hray_submodule
    have hsum_lineality : ∑ j : Fin q, coeff j • rays j ∈ linealitySubmodule ℝ P := by
      exact (linealitySubmodule ℝ P).sum_mem (fun j _ ↦ hterm_lineality j)
    have hc_lineality : c ∈ linealitySpace ℝ P := by
      have hc_submodule : c ∈ linealitySubmodule ℝ P := by
        rw [hsum]
        exact hsum_lineality
      rw [mem_linealitySubmodule_iff] at hc_submodule
      exact hc_submodule
    exact hc_not_lineality hc_lineality
  rcases hpositive_nonlineality with ⟨j, hjpos, hj_not_lineality⟩
  exact ⟨rays j, hrays j, hface_of_pos j hjpos, hj_not_lineality⟩

/-- An exposed face of `recessionCone ℝ P` whose affine-span direction has
dimension `linealityRank P + 1` contains some point outside `linealitySpace ℝ P`. -/
private lemma exists_nonlineal_mem_recessionFace
    (P R : Set (Fin n → ℝ))
    (hR_exposed : IsExposed ℝ (recessionCone ℝ P) R)
    (hR_dim :
      Module.finrank ℝ (affineSpan ℝ R).direction =
        PolyhedronDecomposition.linealityRank P + 1) :
    ∃ z, z ∈ R ∧ z ∉ linealitySpace ℝ P := by
  by_contra hno
  have hsubset_lineality : R ⊆ linealitySpace ℝ P := by
    intro z hz
    by_contra hz_not_lineality
    exact hno ⟨z, hz, hz_not_lineality⟩
  have hAff_le : affineSpan ℝ R ≤ affineSpan ℝ (linealitySpace ℝ P) :=
    affineSpan_mono ℝ hsubset_lineality
  have hdir_le : (affineSpan ℝ R).direction ≤ linealitySubmodule ℝ P := by
    have hdir_le' :
        (affineSpan ℝ R).direction ≤ (affineSpan ℝ (linealitySpace ℝ P)).direction :=
      AffineSubspace.direction_le hAff_le
    have hlineality_aff :
        affineSpan ℝ (linealitySpace ℝ P) = (linealitySubmodule ℝ P).toAffineSubspace := by
      rw [show linealitySpace ℝ P = (linealitySubmodule ℝ P : Set (Fin n → ℝ)) from
          (coe_linealitySubmodule P).symm]
      exact AffineSubspace.affineSpan_coe (k := ℝ) (linealitySubmodule ℝ P).toAffineSubspace
    have hlineality_dir :
        (affineSpan ℝ (linealitySpace ℝ P)).direction = linealitySubmodule ℝ P := by
      rw [hlineality_aff, Submodule.toAffineSubspace_direction]
    exact hlineality_dir ▸ hdir_le'
  have hfinrank_le :
      Module.finrank ℝ (affineSpan ℝ R).direction ≤ PolyhedronDecomposition.linealityRank P := by
    simpa [PolyhedronDecomposition.linealityRank] using Submodule.finrank_mono hdir_le
  omega

/-- After decomposing a point of an exposed recession face into a cone
part and a lineality part, the cone summand still lies on the same exposed face. -/
private lemma cone_summand_mem_recessionFace
    (P R : Set (Fin n → ℝ))
    (hR_exposed : IsExposed ℝ (recessionCone ℝ P) R)
    {z c l : Fin n → ℝ}
    (hzR : z ∈ R)
    (hl_lineality : l ∈ linealitySpace ℝ P)
    (hz_eq : c + l = z) :
    c ∈ R := by
  have hl_recession : l ∈ linealitySpace ℝ (recessionCone ℝ P) := by
    simpa [linealitySpace_recessionCone_eq P] using hl_lineality
  have htranslated :
      z + (-1 : ℝ) • l ∈ R :=
    linealityTranslate_mem_exposedFace (recessionCone ℝ P) R hR_exposed hzR hl_recession (-1)
  have hstrip : z + (-1 : ℝ) • l = c := by
    calc
      z + (-1 : ℝ) • l = (c + l) + (-1 : ℝ) • l := by rw [hz_eq]
      _ = c := by simp [add_assoc]
  exact hstrip ▸ htranslated

/-- The vertex generators in a decomposition
`P = conv(X) + cone(Y) + lin(P)` meet every minimal face of `P`. -/
theorem convex_generators_meet_minimalFace
    (P : Set (Fin n → ℝ))
    (X Y : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (h_repr : P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P)
    (F : Set (Fin n → ℝ))
    (hF_minimal : IsMinimalFaceOf ℝ P F) :
    ∃ x, x ∈ X ∧ x ∈ F := by
  have hP_convex : Convex ℝ P :=
    convex_of_repr _ _ _ h_repr
  have hX_subset : X ⊆ P :=
    generators_subset_of_repr _ _ _ h_repr
  obtain ⟨z, hzF⟩ := hF_minimal.nonempty
  obtain ⟨q, hq_hull, hqF⟩ :=
    exists_hull_mem_minimalFace_of_repr P X Y F hP_polyhedron h_repr hF_minimal hzF
  -- Strip the cone and lineality parts first, then use extremality to force an actual generator
  -- from `X` onto the minimal face.
  exact
    exists_generator_mem_extremeFace
      P X F hP_convex hX_subset hF_minimal.isExtreme hq_hull hqF

/-- If `P ⊆ ℝ^n` is a nonempty polyhedron and admits a representation
`P = conv(X) + cone(Y) + lin(P)` in which `Conic.cone ℝ Y` is pointed, then every nonempty exposed face
of `P` of dimension `PolyhedronDecomposition.linealityRank P` contains one of the generators from
`X`. -/
theorem convex_generators_meet_lineality_dim_faces
    (P : Set (Fin n → ℝ))
    (X Y : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty)
    (h_repr : P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P)
    (hY_pointed : is_pointed ℝ (Conic.cone ℝ Y)) :
    PolyhedronDecomposition.MeetsEveryLinealityDimensionFace P X := by
  intro F hF_exposed hF_nonempty hF_dim
  have hF_minimal : IsMinimalFaceOf ℝ P F :=
    minimal_face_of_exposed_face_finrank_eq_linealitySubmodule
      P F hP_polyhedron hF_nonempty hF_exposed hF_dim
  -- A nonempty exposed face of this dimension is minimal.
  exact convex_generators_meet_minimalFace P X Y hP_polyhedron h_repr F hF_minimal

/-- If `P ⊆ ℝ^n` is a nonempty polyhedron, `Conic.cone ℝ Y` is pointed, and the
recession cone itself admits the representation
`recessionCone ℝ P = cone(Y) + linealitySpace ℝ P`, then every exposed face of `recessionCone ℝ P` of
dimension `PolyhedronDecomposition.linealityRank P + 1` contains the ray generated by some
`y ∈ Y` with `y ∉ linealitySpace ℝ P`. -/
theorem cone_generators_cover_recession_faces
    (P : Set (Fin n → ℝ))
    (Y : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty)
    (h_recession_repr : recessionCone ℝ P = Conic.cone ℝ Y + linealitySpace ℝ P)
    (hY_pointed : is_pointed ℝ (Conic.cone ℝ Y)) :
    PolyhedronDecomposition.ContainsGeneratorRayInEveryLinealitySuccDimensionRecessionFace P
      Y := by
  intro R hR_exposed hR_dim
  have hY_subset : Y ⊆ recessionCone ℝ P := by
    intro y hy
    -- Each listed generator is a recession direction because it appears in the explicit
    -- recession-cone decomposition with zero lineality part.
    rw [h_recession_repr]
    exact Set.mem_add.mpr ⟨y, Conic.subset_cone Y hy, 0, zero_mem_linealitySpace, by simp⟩
  obtain ⟨z, hzR, hz_not_lineality⟩ :=
    exists_nonlineal_mem_recessionFace P R hR_exposed hR_dim
  have hz_rec : z ∈ recessionCone ℝ P := hR_exposed.subset hzR
  rw [h_recession_repr] at hz_rec
  rcases Set.mem_add.mp hz_rec with ⟨c, hc_cone, l, hl_lineality, hz_eq⟩
  have hcR : c ∈ R :=
    cone_summand_mem_recessionFace P R hR_exposed hzR hl_lineality hz_eq
  have hc_not_lineality : c ∉ linealitySpace ℝ P := by
    intro hc_lineality
    have hc_submodule : c ∈ linealitySubmodule ℝ P := by
      rw [mem_linealitySubmodule_iff]
      exact hc_lineality
    have hl_submodule : l ∈ linealitySubmodule ℝ P := by
      rw [mem_linealitySubmodule_iff]
      exact hl_lineality
    have hz_submodule : z ∈ linealitySubmodule ℝ P := by
      simpa [hz_eq] using (linealitySubmodule ℝ P).add_mem hc_submodule hl_submodule
    exact hz_not_lineality (by
      rw [mem_linealitySubmodule_iff] at hz_submodule
      exact hz_submodule)
  obtain ⟨y, hyY, hyR, hy_not_lineality⟩ :=
    exists_nonlineal_generator_mem_recessionFace
      P Y R hY_subset hR_exposed hc_cone hcR hc_not_lineality
  refine ⟨y, hyY, hy_not_lineality, ?_⟩
  -- Once one generator lies on the exposed recession face, the whole generated ray does as well.
  exact exposedRecessionFace_contains_ray P R hR_exposed hyR

/-- For a nonempty real matrix polyhedron, chosen representatives of every minimal face
and of every exposed recession face of dimension one above lineality give a decomposition
into the convex hull of the first family, the conic hull of the second, and ambient lineality.
The recession representatives must lie outside lineality. Conversely, in any such
representation with a pointed generating cone, the convex generators meet every nonempty
exposed face of lineality dimension. If the recession cone is also the sum of the
generating cone and lineality, every exposed recession face of dimension one above
lineality contains the full ray of a generator outside lineality. -/
theorem finite_face_decomposition
    (p q : ℕ)
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty)
    (minimalFaces : Fin p → Set (Fin n → ℝ))
    (recessionFaces : Fin q → Set (Fin n → ℝ))
    (v : Fin p → Fin n → ℝ)
    (r : Fin q → Fin n → ℝ)
    (h_minimalFaces_face : ∀ i : Fin p, IsMinimalFaceOf ℝ P (minimalFaces i))
    (h_minimalFaces_cover :
      ∀ F : Set (Fin n → ℝ), IsMinimalFaceOf ℝ P F → ∃ i : Fin p, minimalFaces i = F)
    (h_recessionFaces_face : ∀ i : Fin q, IsExposed ℝ (recessionCone ℝ P) (recessionFaces i))
    (h_recessionFaces_dim :
      ∀ i : Fin q,
        Module.finrank ℝ (affineSpan ℝ (recessionFaces i)).direction =
          PolyhedronDecomposition.linealityRank P + 1)
    (h_recessionFaces_cover :
      ∀ R : Set (Fin n → ℝ),
        IsExposed ℝ (recessionCone ℝ P) R →
        Module.finrank ℝ (affineSpan ℝ R).direction =
          PolyhedronDecomposition.linealityRank P + 1 →
          ∃ i : Fin q, recessionFaces i = R)
    (hv : ∀ i : Fin p, v i ∈ minimalFaces i)
    (hr : ∀ i : Fin q, r i ∈ recessionFaces i)
    (hr_not_mem_lineality : ∀ i : Fin q, r i ∉ linealitySpace ℝ P) :
    P = convexHull ℝ (Set.range v) + Conic.cone ℝ (Set.range r) + linealitySpace ℝ P ∧
      ∀ X Y : Set (Fin n → ℝ),
        P = convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P →
        is_pointed ℝ (Conic.cone ℝ Y) →
          PolyhedronDecomposition.MeetsEveryLinealityDimensionFace P X ∧
            (recessionCone ℝ P = Conic.cone ℝ Y + linealitySpace ℝ P →
              PolyhedronDecomposition.ContainsGeneratorRayInEveryLinealitySuccDimensionRecessionFace
                P Y) := by
  constructor
  · -- Use the prescribed representatives for the forward decomposition.
    exact eq_hull_add_cone_add_lineality_of_faces
      p q P hP_polyhedron hP_nonempty minimalFaces recessionFaces v r
      h_minimalFaces_face h_minimalFaces_cover h_recessionFaces_face h_recessionFaces_dim
      h_recessionFaces_cover hv hr hr_not_mem_lineality
  · intro X Y h_repr hY_pointed
    -- Apply the two converse statements to the given representations.
    refine ⟨?_, ?_⟩
    · exact convex_generators_meet_lineality_dim_faces
        P X Y hP_polyhedron hP_nonempty h_repr hY_pointed
    · intro h_recession_repr
      exact cone_generators_cover_recession_faces
        P Y hP_polyhedron hP_nonempty h_recession_repr hY_pointed

end PolyhedronDecomposition
