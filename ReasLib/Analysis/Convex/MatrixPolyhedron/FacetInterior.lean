/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCharacterization
public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import ReasLib.Optimization.LinearProgramming.AffineHull
import ReasLib.Optimization.LinearProgramming.StrictFeasibility
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.AffineSubspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public import Mathlib.Analysis.Convex.Independent

/-!
# Relative interiors of facets

A relative interior point of a facet satisfies the inequalities for other facets
strictly in a minimal matrix description. For a full-dimensional polyhedron the
midpoint of relative interior points of two distinct facets lies in the ambient
interior. Every frontier point of a closed full-dimensional polyhedron lies on a
facet, and points chosen from the relative interiors of distinct facets are
convex independent.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 6.2.2 and 6.5.
-/

public section

open Set
open scoped Matrix

variable {p : ℕ}

/-- If an intrinsic-interior point of the singleton active face for row `j` is tight on
row `i`, the entire face for row `j` is contained in the singleton active face for row `i`. -/
lemma singletonActiveFace_subset_of_intrinsicInterior_tight
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {i j : Fin m}
    {x : Fin p → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (active_constraint_face A b ({j} : Set (Fin m))))
    (hxi : Matrix.mulVec A x i = b i) :
    active_constraint_face A b ({j} : Set (Fin m)) ⊆
      active_constraint_face A b ({i} : Set (Fin m)) := by
  let Fj : Set (Fin p → ℝ) := active_constraint_face A b ({j} : Set (Fin m))
  intro y hy
  have hyP : y ∈ primal_feasible_region A b := mem_polyhedron_of_mem_active_constraint_face hy
  have hyi_eq : Matrix.mulVec A y i = b i := by
    by_cases hyi_eq : Matrix.mulVec A y i = b i
    · exact hyi_eq
    · -- Extending the segment from `y` past `x` within the face would violate row `i`
      -- if that row were strict at `y`.
      have hyi_lt : Matrix.mulVec A y i < b i := lt_of_le_of_ne (hyP i) hyi_eq
      rcases mem_intrinsicInterior.mp hx with ⟨xAff, hxAffInt, hxAff_eq⟩
      -- Local instance justification (torsor witness): the relative-interior witness supplies a
      -- base point for the affine-span subtype used by homotheties.
      -- Local instance justification (proof-local temporary data): The chosen point xAff witnesses nonemptiness of the affine span of this facet.
      letI : Nonempty ↥(affineSpan ℝ Fj) := ⟨xAff⟩
      have hyAff_mem : y ∈ affineSpan ℝ Fj := subset_affineSpan ℝ Fj hy
      let yAff : affineSpan ℝ Fj := ⟨y, hyAff_mem⟩
      have hhom :
          ∀ᶠ a in nhdsWithin (1 : ℝ) (Ioi (1 : ℝ)),
            AffineMap.homothety yAff a xAff ∈
              ((↑) ⁻¹' Fj : Set (affineSpan ℝ Fj)) := by
        exact
          (eventually_homothety_mem_of_mem_interior ℝ yAff hxAffInt).filter_mono
            nhdsWithin_le_nhds
      rcases (hhom.and self_mem_nhdsWithin).exists with ⟨a, haFace, haOne⟩
      have ha_gt : 1 < a := by simpa using haOne
      have hhom_eq :
          ((AffineMap.homothety yAff a xAff : affineSpan ℝ Fj) : Fin p → ℝ) =
            AffineMap.homothety y a x := by
        ext k
        simp [yAff, hxAff_eq, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply]
      have hpointFace : AffineMap.homothety y a x ∈ Fj := by
        rw [← hhom_eq]
        exact haFace
      have hpointP : AffineMap.homothety y a x ∈ primal_feasible_region A b :=
        mem_polyhedron_of_mem_active_constraint_face hpointFace
      have hrow :
          Matrix.mulVec A (AffineMap.homothety y a x) i =
            a * b i + (1 - a) * Matrix.mulVec A y i := by
        calc
          Matrix.mulVec A (AffineMap.homothety y a x) i =
              Matrix.mulVec A ((1 - a) • y + a • x) i := by
                simp [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
          _ = (1 - a) * Matrix.mulVec A y i + a * Matrix.mulVec A x i := by
                simp [Matrix.mulVec_add, Matrix.mulVec_smul]
          _ = a * Matrix.mulVec A x i + (1 - a) * Matrix.mulVec A y i := by ring
          _ = a * b i + (1 - a) * Matrix.mulVec A y i := by rw [hxi]
      have hrow_gt : b i < Matrix.mulVec A (AffineMap.homothety y a x) i := by
        have hneg : 1 - a < 0 := by linarith
        rw [hrow]
        have hmul_lt :
            (1 - a) * b i < (1 - a) * Matrix.mulVec A y i :=
          mul_lt_mul_of_neg_left hyi_lt hneg
        nlinarith
      exact False.elim ((not_lt_of_ge (hpointP i)) hrow_gt)
  refine (mem_active_constraint_face_iff).2 ?_
  constructor
  · intro k hk
    have hki : k = i := by simpa using hk
    simpa [hki] using hyi_eq
  · intro k _hk
    exact hyP k

/-- An intrinsic-interior point of the singleton facet for row `j` satisfies a remaining
row `i` strictly if the singleton active faces of the two rows are distinct. -/
lemma intrinsicInteriorPoint_strictOnDistinctMinimalRow
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {i j : Fin m}
    (hi : i ∈ remaining_inequality_indices A b)
    (hfacet :
      is_facet (primal_feasible_region A b)
        (active_constraint_face A b ({j} : Set (Fin m))))
    (hfaces_ne :
      active_constraint_face A b ({i} : Set (Fin m)) ≠
        active_constraint_face A b ({j} : Set (Fin m)))
    {x : Fin p → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (active_constraint_face A b ({j} : Set (Fin m)))) :
    Matrix.mulVec A x i < b i := by
  have hxFace : x ∈ active_constraint_face A b ({j} : Set (Fin m)) :=
    intrinsicInterior_subset hx
  have hxP : x ∈ primal_feasible_region A b := mem_polyhedron_of_mem_active_constraint_face hxFace
  by_contra hnot
  have hxi_eq : Matrix.mulVec A x i = b i := le_antisymm (hxP i) (not_lt.mp hnot)
  have hsubset :
      active_constraint_face A b ({j} : Set (Fin m)) ⊆
        active_constraint_face A b ({i} : Set (Fin m)) :=
    singletonActiveFace_subset_of_intrinsicInterior_tight hx hxi_eq
  have hfaces_eq :
      active_constraint_face A b ({i} : Set (Fin m)) =
        active_constraint_face A b ({j} : Set (Fin m)) :=
    singletonActiveConstraintFace_eq_of_subset_of_isFacet A b i j hi hfacet hsubset
  exact hfaces_ne hfaces_eq

/-- The midpoint of two points in the respective intrinsic interiors of distinct facets of a
full-dimensional convex polyhedron lies in its ambient interior. -/
lemma midpoint_memInterior_of_distinctFacetInteriorPoints
    {K F F' : Set (Fin p → ℝ)}
    (hpoly : is_polyhedron K)
    (hconv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤)
    (hF : IsFacetOf K F)
    (hF' : IsFacetOf K F')
    (hFF' : F ≠ F')
    {x y : Fin p → ℝ}
    (hx : x ∈ intrinsicInterior ℝ F)
    (hy : y ∈ intrinsicInterior ℝ F') :
    midpoint ℝ x y ∈ interior K := by
  -- Represent both facets by active rows and prove strictness on the remaining subsystem.
  rcases hpoly with ⟨m, A, b, rfl⟩
  have hK_nonempty : (primal_feasible_region A b).Nonempty := by
    rcases (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).2 hfull with ⟨z, hz⟩
    exact ⟨z, interior_subset hz⟩
  rcases isFacetOf_iff.mp hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  rcases isFacetOf_iff.mp hF' with ⟨hF'_nonempty, hF'_exposed, hF'_codim⟩
  have hF_facet : is_facet (primal_feasible_region A b) F :=
    isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
      A b F hF_exposed hF_nonempty hF_codim
  have hF'_facet : is_facet (primal_feasible_region A b) F' :=
    isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
      A b F' hF'_exposed hF'_nonempty hF'_codim
  rcases exists_eq_active_constraint_face_singleton_of_is_facet A b hK_nonempty F hF_facet with
    ⟨j, hF_eq⟩
  rcases exists_eq_active_constraint_face_singleton_of_is_facet A b hK_nonempty F' hF'_facet with
    ⟨j', hF'_eq⟩
  let Fj : Set (Fin p → ℝ) := active_constraint_face A b ({j.1} : Set (Fin m))
  let Fj' : Set (Fin p → ℝ) := active_constraint_face A b ({j'.1} : Set (Fin m))
  have hxFj : x ∈ intrinsicInterior ℝ Fj := by
    simpa [Fj, hF_eq] using hx
  have hyFj' : y ∈ intrinsicInterior ℝ Fj' := by
    simpa [Fj', hF'_eq] using hy
  have hxFj_mem : x ∈ Fj := intrinsicInterior_subset hxFj
  have hyFj'_mem : y ∈ Fj' := intrinsicInterior_subset hyFj'
  have hxP : x ∈ primal_feasible_region A b := mem_polyhedron_of_mem_active_constraint_face hxFj_mem
  have hyP : y ∈ primal_feasible_region A b := mem_polyhedron_of_mem_active_constraint_face hyFj'_mem
  have hFj_ne_Fj' : Fj ≠ Fj' := by
    intro hEq
    apply hFF'
    calc
      F = Fj := hF_eq
      _ = Fj' := hEq
      _ = F' := hF'_eq.symm
  have hFj_facet :
      is_facet (primal_feasible_region A b) Fj := by
    simpa [Fj, hF_eq] using hF_facet
  have hFj'_facet :
      is_facet (primal_feasible_region A b) Fj' := by
    simpa [Fj', hF'_eq] using hF'_facet
  have hstrict_remaining :
      ∀ i : {i // i ∈ remaining_inequality_indices A b},
        (remaining_inequality_matrix A b *ᵥ midpoint ℝ x y) i <
          remaining_inequality_rhs A b i := by
    intro i
    let Fi : Set (Fin p → ℝ) := active_constraint_face A b ({i.1} : Set (Fin m))
    have hmid_row :
        (A *ᵥ midpoint ℝ x y) i.1 =
          (1 / 2 : ℝ) * (A *ᵥ x) i.1 + (1 / 2 : ℝ) * (A *ᵥ y) i.1 := by
      calc
        (A *ᵥ midpoint ℝ x y) i.1
            = (A *ᵥ ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)) i.1 := by
                simp [midpoint, AffineMap.lineMap_apply_module]
        _ = (1 - (1 / 2 : ℝ)) * (A *ᵥ x) i.1 + (1 / 2 : ℝ) * (A *ᵥ y) i.1 := by
              simp [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = (1 / 2 : ℝ) * (A *ᵥ x) i.1 + (1 / 2 : ℝ) * (A *ᵥ y) i.1 := by ring
    by_cases hiF : Fi = Fj
    · -- On the defining row class of `F`, `x` is tight and `y` is strict because the facets are
      -- distinct.
      have hxFi : x ∈ Fi := by
        simpa [Fi, hiF] using hxFj_mem
      have hxi_eq : (A *ᵥ x) i.1 = b i.1 := by
        have hi_singleton : i.1 ∈ ({i.1} : Set (Fin m)) := by simp
        exact (mem_active_constraint_face_iff.mp hxFi).1 i.1 hi_singleton
      have hiF_ne_Fj' : Fi ≠ Fj' := by
        intro hEq
        apply hFj_ne_Fj'
        calc
          Fj = Fi := hiF.symm
          _ = Fj' := hEq
      have hyi_lt : (A *ᵥ y) i.1 < b i.1 :=
        intrinsicInteriorPoint_strictOnDistinctMinimalRow i.2 hFj'_facet hiF_ne_Fj' hyFj'
      have hmid_lt : (A *ᵥ midpoint ℝ x y) i.1 < b i.1 := by
        rw [hmid_row]
        linarith
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using hmid_lt
    · by_cases hiF' : Fi = Fj'
      · -- Symmetrically, on the defining row class of `F'`, `y` is tight and `x` is strict.
        have hyFi : y ∈ Fi := by
          simpa [Fi, hiF'] using hyFj'_mem
        have hyi_eq : (A *ᵥ y) i.1 = b i.1 := by
          have hi_singleton : i.1 ∈ ({i.1} : Set (Fin m)) := by simp
          exact (mem_active_constraint_face_iff.mp hyFi).1 i.1 hi_singleton
        have hiF'_ne_Fj : Fi ≠ Fj := by
          intro hEq
          apply hFj_ne_Fj'
          calc
            Fj = Fi := hEq.symm
            _ = Fj' := hiF'
        have hxi_lt : (A *ᵥ x) i.1 < b i.1 :=
          intrinsicInteriorPoint_strictOnDistinctMinimalRow i.2 hFj_facet hiF'_ne_Fj hxFj
        have hmid_lt : (A *ᵥ midpoint ℝ x y) i.1 < b i.1 := by
          rw [hmid_row]
          linarith
        simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using hmid_lt
      · -- Away from both facet row classes, both intrinsic-interior points are strict.
        have hxi_lt : (A *ᵥ x) i.1 < b i.1 :=
          intrinsicInteriorPoint_strictOnDistinctMinimalRow i.2 hFj_facet hiF hxFj
        have hyi_lt : (A *ᵥ y) i.1 < b i.1 :=
          intrinsicInteriorPoint_strictOnDistinctMinimalRow i.2 hFj'_facet hiF' hyFj'
        have hmid_lt : (A *ᵥ midpoint ℝ x y) i.1 < b i.1 := by
          rw [hmid_row]
          linarith
        simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using hmid_lt
  have hmidInterior_remaining :
      midpoint ℝ x y ∈
        interior {z : Fin p → ℝ |
          remaining_inequality_matrix A b *ᵥ z ≤ remaining_inequality_rhs A b} :=
    @strictRows_memInterior_linearInequalitySet p {i // i ∈ remaining_inequality_indices A b}
      (Fintype.ofFinite _) (Classical.decEq _) _ _ _ hstrict_remaining
  have himp_eq_univ :
      ({z : Fin p → ℝ | implicit_equality_matrix A b *ᵥ z = implicit_equality_rhs A b} :
        Set (Fin p → ℝ)) = Set.univ := by
    rw [← LinearProgramming.affineSpan_primal_eq_implicit_eq_set A b]
    simp [hfull]
  have hK_eq_remaining :
      primal_feasible_region A b =
        {z : Fin p → ℝ |
          remaining_inequality_matrix A b *ᵥ z ≤ remaining_inequality_rhs A b} := by
    ext z
    rw [primal_feasible_region_eq_implicit_eq_and_remaining_subsystems]
    constructor
    · intro hz
      exact hz.2
    · intro hz
      refine ⟨?_, hz⟩
      have hzImp :
          z ∈ ({z : Fin p → ℝ |
            implicit_equality_matrix A b *ᵥ z = implicit_equality_rhs A b} : Set (Fin p → ℝ)) := by
        simp [himp_eq_univ]
      simpa using hzImp
  change midpoint ℝ x y ∈ interior (primal_feasible_region A b)
  rwa [hK_eq_remaining]

/-- A subset of `K` is contained in an extreme face of `K` if one of its intrinsic-interior
points belongs to that extreme face. -/
lemma subset_extreme_of_intrinsicInterior_mem
    {K F G : Set (Fin p → ℝ)} {x : Fin p → ℝ}
    (hFK : F ⊆ K)
    (hxF : x ∈ intrinsicInterior ℝ F)
    (hG : IsExtreme ℝ K G)
    (hxG : x ∈ G) :
    F ⊆ G := by
  intro y hyF
  rcases mem_intrinsicInterior.mp hxF with ⟨xAff, hxAffInterior, hxAff_eq⟩
  -- Local instance justification (proof-local temporary data): The intrinsic-interior representative supplies the affine-span torsor witness needed for homothety.
  letI : Nonempty ↥(affineSpan ℝ F) := ⟨xAff⟩
  have hyAff_mem : y ∈ affineSpan ℝ F := subset_affineSpan ℝ F hyF
  let yAff : affineSpan ℝ F := ⟨y, hyAff_mem⟩
  have hhom :
      ∀ᶠ δ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
        AffineMap.homothety yAff δ xAff ∈
          ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := by
    exact
      (eventually_homothety_mem_of_mem_interior ℝ yAff hxAffInterior).filter_mono
        nhdsWithin_le_nhds
  rcases (hhom.and self_mem_nhdsWithin).exists with ⟨δ, hδF, hδgt⟩
  have hδgt' : 1 < δ := by
    simpa using hδgt
  have hz_eq :
      ((AffineMap.homothety yAff δ xAff : affineSpan ℝ F) : Fin p → ℝ) =
        AffineMap.homothety y δ x := by
    ext k
    simp [yAff, hxAff_eq, AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply]
  have hzF : AffineMap.homothety y δ x ∈ F := by
    rw [← hz_eq]
    exact hδF
  have hδpos : 0 < δ := zero_lt_one.trans hδgt'
  have hδinv : δ⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hδpos, inv_lt_one_of_one_lt₀ hδgt'⟩
  have hline :
      AffineMap.lineMap y (AffineMap.homothety y δ x) δ⁻¹ = x := by
    rw [← AffineMap.homothety_eq_lineMap, ← AffineMap.homothety_mul_apply]
    simp [hδpos.ne']
  have hx_segment : x ∈ openSegment ℝ y (AffineMap.homothety y δ x) := by
    have hline_mem :=
      lineMap_mem_openSegment (𝕜 := ℝ) y (AffineMap.homothety y δ x) hδinv
    rwa [hline] at hline_mem
  exact hG.left_mem_of_mem_openSegment (hFK hyF) (hFK hzF) hxG hx_segment

/-- Two facets of a polyhedron are equal if one contains the other. -/
lemma isFacetOf_eq_of_subset_of_is_polyhedron
    {K F G : Set (Fin p → ℝ)}
    (hpoly : is_polyhedron K)
    (hF : IsFacetOf K F)
    (hG : IsFacetOf K G)
    (hFG : F ⊆ G) :
    F = G := by
  rcases hpoly with ⟨m, A, b, rfl⟩
  have hF_facet : is_facet (primal_feasible_region A b) F :=
    isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
      A b F hF.2.1 hF.1 hF.2.2
  have hG_facet : is_facet (primal_feasible_region A b) G :=
    isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
      A b G hG.2.1 hG.1 hG.2.2
  exact (is_facet_maximal hF_facet (is_facet_to_is_proper_face hG_facet) hFG).symm

/-- Averaging a point outside a facet with a point in the facet's
intrinsic interior gives a point in the ambient interior of a full-dimensional polyhedron. -/
lemma midpoint_memInterior_of_mem_notMem_facet
    {K F : Set (Fin p → ℝ)}
    (hpoly : is_polyhedron K)
    (hconv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤)
    (hF : IsFacetOf K F)
    {x y : (Fin p → ℝ)}
    (hxK : x ∈ K)
    (hxF : x ∉ F)
    (hyF : y ∈ intrinsicInterior ℝ F) :
    midpoint ℝ x y ∈ interior K := by
  -- Present the polyhedron by inequalities and identify the facet with one remaining row.
  rcases hpoly with ⟨m, A, b, rfl⟩
  have hK_nonempty : (primal_feasible_region A b).Nonempty := by
    rcases (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).2 hfull with ⟨z, hz⟩
    exact ⟨z, interior_subset hz⟩
  rcases isFacetOf_iff.mp hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  have hF_facet : is_facet (primal_feasible_region A b) F :=
    isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
      A b F hF_exposed hF_nonempty hF_codim
  rcases exists_eq_active_constraint_face_singleton_of_is_facet
      A b hK_nonempty F hF_facet with ⟨j, hF_eq⟩
  let Fj : Set (Fin p → ℝ) := active_constraint_face A b ({j.1} : Set (Fin m))
  have hyFj : y ∈ intrinsicInterior ℝ Fj := by
    simpa [Fj, hF_eq] using hyF
  have hyFj_mem : y ∈ Fj := intrinsicInterior_subset hyFj
  have hyK : y ∈ primal_feasible_region A b :=
    mem_polyhedron_of_mem_active_constraint_face hyFj_mem
  have hstrict_remaining :
      ∀ i : {i // i ∈ remaining_inequality_indices A b},
        (remaining_inequality_matrix A b *ᵥ midpoint ℝ x y) i <
          remaining_inequality_rhs A b i := by
    intro i
    let Fi : Set (Fin p → ℝ) := active_constraint_face A b ({i.1} : Set (Fin m))
    have hmid_row :
        (A *ᵥ midpoint ℝ x y) i.1 =
          (1 / 2 : ℝ) * (A *ᵥ x) i.1 + (1 / 2 : ℝ) * (A *ᵥ y) i.1 := by
      calc
        (A *ᵥ midpoint ℝ x y) i.1
            = (A *ᵥ ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)) i.1 := by
                simp [midpoint, AffineMap.lineMap_apply_module]
        _ = (1 - (1 / 2 : ℝ)) * (A *ᵥ x) i.1 +
              (1 / 2 : ℝ) * (A *ᵥ y) i.1 := by
                simp [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = (1 / 2 : ℝ) * (A *ᵥ x) i.1 + (1 / 2 : ℝ) * (A *ᵥ y) i.1 := by
              ring
    by_cases hiF : Fi = Fj
    · -- On the facet row, `y` is tight while the point outside the facet is strict.
      have hyFi : y ∈ Fi := by
        simpa [hiF] using hyFj_mem
      have hyi_eq : (A *ᵥ y) i.1 = b i.1 := by
        exact (mem_active_constraint_face_iff.mp hyFi).1 i.1 (by simp)
      have hxi_ne : (A *ᵥ x) i.1 ≠ b i.1 := by
        intro hxi_eq
        apply hxF
        rw [hF_eq]
        change x ∈ Fj
        rw [← hiF]
        refine (mem_active_constraint_face_iff).2 ⟨?_, ?_⟩
        · intro k hk
          have hki : k = i.1 := by simpa using hk
          simpa [hki] using hxi_eq
        · intro k _
          exact hxK k
      have hxi_lt : (A *ᵥ x) i.1 < b i.1 :=
        lt_of_le_of_ne (hxK i.1) hxi_ne
      have hmid_lt : (A *ᵥ midpoint ℝ x y) i.1 < b i.1 := by
        rw [hmid_row, hyi_eq]
        linarith
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using hmid_lt
    · -- On every other remaining row, `y` is strict and `x` is weakly feasible.
      have hyi_lt : (A *ᵥ y) i.1 < b i.1 :=
        intrinsicInteriorPoint_strictOnDistinctMinimalRow
          i.2 (by
            simpa only [hF_eq] using hF_facet)
          hiF hyFj
      have hmid_lt : (A *ᵥ midpoint ℝ x y) i.1 < b i.1 := by
        rw [hmid_row]
        linarith [hxK i.1]
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using hmid_lt
  have hmidInterior_remaining :
      midpoint ℝ x y ∈
        interior {z : (Fin p → ℝ) |
          remaining_inequality_matrix A b *ᵥ z ≤ remaining_inequality_rhs A b} :=
    @strictRows_memInterior_linearInequalitySet p {i // i ∈ remaining_inequality_indices A b}
      (Fintype.ofFinite _) (Classical.decEq _) _ _ _ hstrict_remaining
  have himp_eq_univ :
      ({z : (Fin p → ℝ) | implicit_equality_matrix A b *ᵥ z = implicit_equality_rhs A b} : Set (Fin p → ℝ)) =
        Set.univ := by
    rw [← LinearProgramming.affineSpan_primal_eq_implicit_eq_set
      (A := A) (b := b)]
    simp [hfull]
  have hK_eq_remaining :
      primal_feasible_region A b =
        {z : (Fin p → ℝ) | remaining_inequality_matrix A b *ᵥ z ≤ remaining_inequality_rhs A b} := by
    ext z
    rw [primal_feasible_region_eq_implicit_eq_and_remaining_subsystems]
    constructor
    · intro hz
      exact hz.2
    · intro hz
      refine ⟨?_, hz⟩
      have hzImp :
          z ∈ ({z : (Fin p → ℝ) |
            implicit_equality_matrix A b *ᵥ z = implicit_equality_rhs A b} : Set (Fin p → ℝ)) := by
        simp [himp_eq_univ]
      simpa using hzImp
  change midpoint ℝ x y ∈ interior (primal_feasible_region A b)
  rwa [hK_eq_remaining]


/-- Every frontier point of a closed full-dimensional polyhedron belongs
to a facet in the canonical `IsFacetOf` sense. -/
lemma exists_facet_containing_mem_frontier
    {K : Set (Fin p → ℝ)}
    (hpoly : is_polyhedron K)
    (hclosed : IsClosed K)
    (hfull : affineSpan ℝ K = ⊤)
    {x : (Fin p → ℝ)}
    (hxFrontier : x ∈ frontier K) :
    ∃ F : Set (Fin p → ℝ), IsFacetOf K F ∧ x ∈ F := by
  have hpolyWitness : is_polyhedron K := hpoly
  rcases hpoly with ⟨m, A, b, rfl⟩
  have hxK : x ∈ primal_feasible_region A b := by
    have hxClosure : x ∈ closure (primal_feasible_region A b) := frontier_subset_closure hxFrontier
    change IsClosed (primal_feasible_region A b) at hclosed
    rwa [hclosed.closure_eq] at hxClosure
  have hxNotInterior : x ∉ interior (primal_feasible_region A b) :=
    (mem_frontier_iff_notMem_interior hxK).mp hxFrontier
  have hK_nonempty : (primal_feasible_region A b).Nonempty := ⟨x, hxK⟩
  have himp_eq_univ :
      ({z : (Fin p → ℝ) | implicit_equality_matrix A b *ᵥ z = implicit_equality_rhs A b} : Set (Fin p → ℝ)) =
        Set.univ := by
    rw [← LinearProgramming.affineSpan_primal_eq_implicit_eq_set
      (A := A) (b := b)]
    simp [hfull]
  have hK_eq_remaining :
      primal_feasible_region A b =
        {z : (Fin p → ℝ) | remaining_inequality_matrix A b *ᵥ z ≤ remaining_inequality_rhs A b} := by
    ext z
    rw [primal_feasible_region_eq_implicit_eq_and_remaining_subsystems]
    constructor
    · intro hz
      exact hz.2
    · intro hz
      refine ⟨?_, hz⟩
      have hzImp :
          z ∈ ({z : (Fin p → ℝ) |
            implicit_equality_matrix A b *ᵥ z = implicit_equality_rhs A b} : Set (Fin p → ℝ)) := by
        simp [himp_eq_univ]
      simpa using hzImp
  have htight :
      ∃ i : {i // i ∈ remaining_inequality_indices A b}, (A *ᵥ x) i.1 = b i.1 := by
    by_contra hnone
    have hstrict :
        ∀ i : {i // i ∈ remaining_inequality_indices A b},
          (remaining_inequality_matrix A b *ᵥ x) i < remaining_inequality_rhs A b i := by
      intro i
      have hle : (A *ᵥ x) i.1 ≤ b i.1 := hxK i.1
      have hne : (A *ᵥ x) i.1 ≠ b i.1 := by
        intro heq
        exact hnone ⟨i, heq⟩
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using
        lt_of_le_of_ne hle hne
    have hxInteriorRemaining :
        x ∈ interior {z : (Fin p → ℝ) |
          remaining_inequality_matrix A b *ᵥ z ≤ remaining_inequality_rhs A b} :=
      @strictRows_memInterior_linearInequalitySet p {i // i ∈ remaining_inequality_indices A b}
        (Fintype.ofFinite _) (Classical.decEq _) _ _ _ hstrict
    exact hxNotInterior (by simpa [hK_eq_remaining] using hxInteriorRemaining)
  rcases htight with ⟨i, hxi⟩
  let H : Set (Fin p → ℝ) := active_constraint_face A b ({i.1} : Set (Fin m))
  have hxH : x ∈ H := by
    refine (mem_active_constraint_face_iff).2 ⟨?_, ?_⟩
    · intro j hj
      have hji : j = i.1 := by simpa using hj
      simpa [hji] using hxi
    · intro j _
      exact hxK j
  have hH_subset : H ⊆ primal_feasible_region A b := by
    intro y hy
    exact mem_polyhedron_of_mem_active_constraint_face hy
  have hH_ne : H ≠ primal_feasible_region A b := by
    intro hHK
    have hiImplicit : is_implicit_equality A b i.1 := by
      intro y hy
      have hyH : y ∈ H := by
        rw [hHK]
        exact hy
      exact (mem_active_constraint_face_iff.mp hyH).1 i.1 (by simp)
    exact (mem_remaining_inequality_indices_iff A b i.1).mp i.2 hiImplicit
  have hH_proper : is_proper_face (primal_feasible_region A b) H := by
    refine (is_proper_face_iff).2 ⟨active_constraint_face_isExposed A b _, ⟨x, hxH⟩, ?_⟩
    exact ssubset_iff_subset_ne.mpr ⟨hH_subset, hH_ne⟩
  rcases exists_is_facet_superset_of_is_proper_face hpolyWitness hH_proper with
    ⟨F, hF_facet, hHF⟩
  rcases (is_proper_face_iff.mp hF_facet.isProper) with
    ⟨hF_exposed, hF_nonempty, _⟩
  have hF_codim :
      Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction :=
    ((is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A b hK_nonempty F hF_exposed).mp hF_facet).2
  exact ⟨F, (isFacetOf_iff).2 ⟨hF_nonempty, hF_exposed, hF_codim⟩, hHF hxH⟩

/-- Points chosen from the intrinsic interiors of distinct facets of a convex polyhedron are
convex independent. -/
lemma facetInteriorWitnesses_convexIndependent
    {ι : Type*} {K : Set (Fin p → ℝ)}
    (hpoly : is_polyhedron K)
    (hconv : Convex ℝ K)
    (F : ι → {G : Set (Fin p → ℝ) // IsFacetOf K G})
    (hFinj : Function.Injective F)
    (z : ι → (Fin p → ℝ))
    (hz : ∀ i, z i ∈ intrinsicInterior ℝ (F i).1) :
    ConvexIndependent ℝ z := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hzi
  have hgenerators : z '' (s \ {i}) ⊆ K \ (F i).1 := by
    rintro _ ⟨j, hj, rfl⟩
    constructor
    · exact (F j).2.2.1.subset (intrinsicInterior_subset (hz j))
    · intro hzFi
      have hFjSubsetFi : (F j).1 ⊆ (F i).1 :=
        subset_extreme_of_intrinsicInterior_mem (F j).2.2.1.subset (hz j)
          (F i).2.2.1.isExtreme hzFi
      have hFji : (F j).1 = (F i).1 :=
        isFacetOf_eq_of_subset_of_is_polyhedron hpoly (F j).2 (F i).2 hFjSubsetFi
      have hji : j = i := hFinj (Subtype.ext hFji)
      exact hj.2 hji
  have hziDiff : z i ∈ K \ (F i).1 :=
    convexHull_min hgenerators (IsExtreme.convex_diff hconv (F i).2.2.1.isExtreme) hzi
  exact hziDiff.2 (intrinsicInterior_subset (hz i))
