/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.Constraints.ExposedFace
import ReasLib.Analysis.Convex.SupportingHyperplane

/-!
# Traces of facets of a two-set convex hull

A facet of the convex hull of a union of two sets is defined by a
supporting equality. This equality cuts out an exposed face in each
of the two sets, allowing an empty trace if the bound is not attained
there. The convex hull of the union of the traces recovers the facet,
so the map to ordered pairs of exposed faces is injective on facets.
-/

public section

namespace MatrixPolyhedron

open scoped BigOperators Matrix

variable {d : ℕ}

/-- Every facet of the convex hull of two sets is cut out by one supporting equality.
Its intersections with the two sets are exposed faces whose convex hull recovers the facet. -/
lemma facet_eq_convexHull_branch_traces
    {Pi1 Pi2 F : Set (Fin d → ℝ)}
    (hFacet : IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F) :
    ∃ c : Fin d → ℝ, ∃ δ : ℝ,
      is_valid_inequality (convexHull ℝ (Pi1 ∪ Pi2)) c δ ∧
      F = face_set (convexHull ℝ (Pi1 ∪ Pi2)) c δ ∧
      IsExposed ℝ Pi1 (Pi1 ∩ F) ∧
      IsExposed ℝ Pi2 (Pi2 ∩ F) ∧
      Pi1 ∩ F = face_set Pi1 c δ ∧
      Pi2 ∩ F = face_set Pi2 c δ ∧
      F = convexHull ℝ ((Pi1 ∩ F) ∪ (Pi2 ∩ F)) := by
  let H : Set (Fin d → ℝ) := convexHull ℝ (Pi1 ∪ Pi2)
  rcases (isFacetOf_iff.mp hFacet) with ⟨hF_nonempty, hF_exposed, _⟩
  -- Write the facet as the equality set of one valid inequality.
  rcases hF_exposed.exists_eq_face_set_of_nonempty hF_nonempty with ⟨c, δ, hvalid, hF_eq⟩
  have hPi1_subset : Pi1 ⊆ H := by
    intro x hx
    exact subset_convexHull ℝ (Pi1 ∪ Pi2) (Or.inl hx)
  have hPi2_subset : Pi2 ⊆ H := by
    intro x hx
    exact subset_convexHull ℝ (Pi1 ∪ Pi2) (Or.inr hx)
  have hPi1_exposed : IsExposed ℝ Pi1 (Pi1 ∩ F) := by
    -- Restrict the supporting equality face from the hull back to the first branch.
    rw [hF_eq]
    exact isExposed_inter_face_set_of_valid_inequality hPi1_subset hvalid
  have hPi2_exposed : IsExposed ℝ Pi2 (Pi2 ∩ F) := by
    -- The same supporting equality cuts out the second branch trace as an exposed face.
    rw [hF_eq]
    exact isExposed_inter_face_set_of_valid_inequality hPi2_subset hvalid
  have hPi1_eq : Pi1 ∩ F = face_set Pi1 c δ := by
    -- The first branch trace is literally the restricted equality face.
    rw [hF_eq]
    exact inter_face_set_eq_of_subset hPi1_subset
  have hPi2_eq : Pi2 ∩ F = face_set Pi2 c δ := by
    -- The second branch trace has the same canonical face-set description.
    rw [hF_eq]
    exact inter_face_set_eq_of_subset hPi2_subset
  have hUnion_valid :
      Pi1 ∪ Pi2 ⊆ ((dotProductStrongDual c).toLinearMap) ⁻¹' Set.Iic δ := by
    intro x hx
    have hxH : x ∈ H := subset_convexHull ℝ (Pi1 ∪ Pi2) hx
    simpa [Set.mem_preimage, dotProductStrongDual_apply] using (is_valid_inequality_iff.mp hvalid hxH)
  have hFace_eq_hyperplane :
      face_set H c δ = H ∩ ((dotProductStrongDual c).toLinearMap) ⁻¹' ({δ} : Set ℝ) := by
    ext x
    simp [Set.mem_preimage, mem_face_set_iff, dotProductStrongDual_apply]
  have hTrace_slice :
      (Pi1 ∪ Pi2) ∩ ((dotProductStrongDual c).toLinearMap) ⁻¹' ({δ} : Set ℝ) =
        (Pi1 ∩ F) ∪ (Pi2 ∩ F) := by
    ext x
    constructor
    · rintro ⟨hxUnion, hxHyper⟩
      rcases hxUnion with hxPi1 | hxPi2
      · left
        refine ⟨hxPi1, ?_⟩
        rw [hF_eq, hFace_eq_hyperplane]
        exact ⟨hPi1_subset hxPi1, hxHyper⟩
      · right
        refine ⟨hxPi2, ?_⟩
        rw [hF_eq, hFace_eq_hyperplane]
        exact ⟨hPi2_subset hxPi2, hxHyper⟩
    · rintro (⟨hxPi1, hxF⟩ | ⟨hxPi2, hxF⟩)
      · refine ⟨Or.inl hxPi1, ?_⟩
        rw [hF_eq, hFace_eq_hyperplane] at hxF
        exact hxF.2
      · refine ⟨Or.inr hxPi2, ?_⟩
        rw [hF_eq, hFace_eq_hyperplane] at hxF
        exact hxF.2
  have hFacet_convexHull :
      F = convexHull ℝ ((Pi1 ∩ F) ∪ (Pi2 ∩ F)) := by
    -- Intersect the hull with its supporting hyperplane and rewrite the boundary slice by traces.
    calc
      F = H ∩ ((dotProductStrongDual c).toLinearMap) ⁻¹' ({δ} : Set ℝ) := by
            rw [hF_eq, hFace_eq_hyperplane]
      _ = convexHull ℝ
            ((Pi1 ∪ Pi2) ∩ ((dotProductStrongDual c).toLinearMap) ⁻¹' ({δ} : Set ℝ)) := by
            simpa [H] using
              convexHull_inter_hyperplane_eq
                (Pi1 ∪ Pi2) ((dotProductStrongDual c).toLinearMap) δ hUnion_valid
      _ = convexHull ℝ ((Pi1 ∩ F) ∪ (Pi2 ∩ F)) := by
            rw [hTrace_slice]
  exact ⟨c, δ, hvalid, hF_eq, hPi1_exposed, hPi2_exposed, hPi1_eq, hPi2_eq, hFacet_convexHull⟩

/-- The ordered pair of intersections of `F` with the two sets `Pi1` and `Pi2`. -/
@[expose] def facetTracePair {α : Type*} (Pi1 Pi2 F : Set α) : Set α × Set α :=
  (Pi1 ∩ F, Pi2 ∩ F)

/-- The trace pair determines each facet of the convex hull of the union of two sets. -/
lemma facetTracePair_injOn
    {Pi1 Pi2 : Set (Fin d → ℝ)} :
    Set.InjOn
      (facetTracePair Pi1 Pi2)
      {F : Set (Fin d → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F} := by
  intro F hF G hG hFG
  rcases facet_eq_convexHull_branch_traces hF with
    ⟨cF, δF, _hvalidF, _hF_eq, _hF1_exposed, _hF2_exposed, _hF1_eq, _hF2_eq, hF_conv⟩
  rcases facet_eq_convexHull_branch_traces hG with
    ⟨cG, δG, _hvalidG, _hG_eq, _hG1_exposed, _hG2_exposed, _hG1_eq, _hG2_eq, hG_conv⟩
  have hLeft : Pi1 ∩ F = Pi1 ∩ G := by
    simpa [facetTracePair] using congrArg Prod.fst hFG
  have hRight : Pi2 ∩ F = Pi2 ∩ G := by
    simpa [facetTracePair] using congrArg Prod.snd hFG
  -- Reconstruct both facets from their trace pairs and compare the resulting convex hulls.
  calc
    F = convexHull ℝ ((Pi1 ∩ F) ∪ (Pi2 ∩ F)) := hF_conv
    _ = convexHull ℝ ((Pi1 ∩ G) ∪ (Pi2 ∩ G)) := by rw [hLeft, hRight]
    _ = G := hG_conv.symm

/-- The two traces of each facet of a two-set convex hull are exposed faces of the respective sets. -/
lemma facetTracePair_image_subset_exposedPairs
    {Pi1 Pi2 : Set (Fin d → ℝ)} :
    facetTracePair Pi1 Pi2 ''
        {F : Set (Fin d → ℝ) | IsFacetOf (convexHull ℝ (Pi1 ∪ Pi2)) F} ⊆
      {T : Set (Fin d → ℝ) × Set (Fin d → ℝ) |
        IsExposed ℝ Pi1 T.1 ∧ IsExposed ℝ Pi2 T.2} := by
  rintro T ⟨F, hF, rfl⟩
  rcases facet_eq_convexHull_branch_traces hF with
    ⟨c, δ, _hvalid, _hF_eq, hF1_exposed, hF2_exposed, _hF1_eq, _hF2_eq, _hF_conv⟩
  -- The geometric reduction already packages both components of the trace pair as exposed faces.
  simpa [facetTracePair] using And.intro hF1_exposed hF2_exposed

end MatrixPolyhedron
