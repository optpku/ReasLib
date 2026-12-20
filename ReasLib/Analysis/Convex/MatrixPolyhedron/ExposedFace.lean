/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
public import ReasLib.Geometry.Convex.Conic
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints
import Mathlib.Tactic.FieldSimp
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession

/-!
# Exposed faces of matrix polyhedra

A polyhedron has finitely many exposed faces, and any two lie in a
unique smallest exposed face. Their affine spans distinguish them,
with a dimension drop under strict inclusion of nonempty faces. A face
of an exposed face is an ambient exposed face contained in it, and
every nonempty exposed face inherits the ambient lineality space.

An equality face is polyhedral. Its recession cone consists of ambient
recession directions annihilated by the defining functional when the
slice is nonempty. For an attained valid inequality, positive dual
multipliers identify rows whose tightness defines the face. An exposed
recession face contains the ray of each of its vectors, and a
one-dimensional such face is the ray of any of its vectors outside
lineality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Sections 3.8, 3.12, and 3.14.
-/

open scoped Matrix

public section

variable {n : ℕ} {P F F' G : Set (Fin n → ℝ)}

/-- The family of exposed faces of a polyhedron is finite. -/
theorem polyhedron_finite_faces (hP : is_polyhedron P) :
    Set.Finite {H : Set (Fin n → ℝ) | IsExposed ℝ P H} := by
  classical
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  -- Every nonempty exposed face is one active-constraint face, and `∅` is the only extra case.
  refine
    ((Set.finite_range (fun I : Set (Fin m) ↦ active_constraint_face A b I)).insert ∅).subset ?_
  intro H hH
  by_cases hH_nonempty : H.Nonempty
  · obtain ⟨I, hI⟩ := exists_eq_active_constraint_face_of_isExposed A b H hH hH_nonempty
    exact Set.mem_insert_of_mem _ ⟨I, hI.symm⟩
  · exact Set.mem_insert_iff.mpr <| Or.inl (Set.not_nonempty_iff_eq_empty.mp hH_nonempty)

/-- Every nonempty exposed face of a polyhedron has the same
lineality space as the polyhedron. -/
theorem linealitySpace_eq_of_nonempty_face
    (hP : is_polyhedron P) (hF : IsExposed ℝ P F) (hF_nonempty : F.Nonempty) :
    linealitySpace ℝ F = linealitySpace ℝ P := by
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  obtain ⟨I, hI⟩ := exists_eq_active_constraint_face_of_isExposed A b F hF hF_nonempty
  obtain ⟨x₀, hx₀⟩ := hF_nonempty
  have hP_nonempty : (primal_feasible_region A b).Nonempty :=
    ⟨x₀, hF.subset hx₀⟩
  have hF_nonempty' :
      (primal_feasible_region
        (activeConstraintFaceMatrix A I)
        (activeConstraintFaceRhs b I)).Nonempty := by
    refine ⟨x₀, ?_⟩
    simpa [active_constraint_face_eq_polyhedronAux, hI] using hx₀
  -- Normalize both lineality spaces to matrix kernels and compare those kernels directly.
  calc
    linealitySpace ℝ F
        = {r : Fin n → ℝ | activeConstraintFaceMatrix A I *ᵥ r = 0} := by
            rw [hI, active_constraint_face_eq_polyhedronAux]
            exact linealitySpace_primal_feasible_region_eq_kernel _ _ hF_nonempty'
    _ = {r : Fin n → ℝ | A *ᵥ r = 0} := by
          ext r
          exact activeConstraintFaceMatrix_mulVec_eq_zero_iff A I r
    _ = linealitySpace ℝ (primal_feasible_region A b) := by
          symm
          exact linealitySpace_primal_feasible_region_eq_kernel A b hP_nonempty

/-- Two exposed faces of a polyhedron are contained in a
unique inclusion-minimal exposed face containing their union. -/
theorem existsUnique_minimal_face_containing_union
    (hP : is_polyhedron P) (hF : IsExposed ℝ P F) (hF' : IsExposed ℝ P F') :
    ∃! H : Set (Fin n → ℝ),
      Minimal (fun K : Set (Fin n → ℝ) ↦ IsExposed ℝ P K ∧ F ∪ F' ⊆ K) H := by
  classical
  let S : Set (Set (Fin n → ℝ)) := {K : Set (Fin n → ℝ) | IsExposed ℝ P K ∧ F ∪ F' ⊆ K}
  have hS_finite : S.Finite := by
    -- The search space is finite because all exposed faces of a polyhedron form a finite family.
    exact (polyhedron_finite_faces hP).subset fun K hK ↦ hK.1
  have hP_mem : P ∈ S := by
    constructor
    · exact IsExposed.refl P
    · intro x hx
      rcases hx with hx | hx
      · exact hF.subset hx
      · exact hF'.subset hx
  obtain ⟨H, _, hHmin_raw⟩ := Set.Finite.exists_le_minimal hS_finite hP_mem
  have hHmin : Minimal (fun K : Set (Fin n → ℝ) ↦ IsExposed ℝ P K ∧ F ∪ F' ⊆ K) H := by
    simpa [S] using hHmin_raw
  refine ⟨H, hHmin, ?_⟩
  intro H' hH'
  have hInter_prop :
      IsExposed ℝ P (H ∩ H') ∧ F ∪ F' ⊆ H ∩ H' := by
    constructor
    · exact hHmin.prop.1.inter hH'.prop.1
    · intro x hx
      exact ⟨hHmin.prop.2 hx, hH'.prop.2 hx⟩
  have hEq : H ∩ H' = H := Minimal.eq_of_subset hHmin hInter_prop Set.inter_subset_left
  have hEq' : H ∩ H' = H' := Minimal.eq_of_subset hH' hInter_prop Set.inter_subset_right
  exact hEq'.symm.trans hEq

/-- Two exposed faces of a polyhedron are distinct
exactly when their affine hulls are distinct. -/
theorem face_ne_iff_affineSpan_ne
    (hP : is_polyhedron P) (hF : IsExposed ℝ P F) (hF' : IsExposed ℝ P F') :
    F ≠ F' ↔ affineSpan ℝ F ≠ affineSpan ℝ F' := by
  constructor
  · intro hFF'
    -- Separate distinct faces by one active row that is tight on one face and
    -- strict at a point of the other face, then transport that separation to affine spans.
    rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
    by_cases hF_empty : F = ∅
    · have hF'_nonempty : F'.Nonempty := by
        by_contra hF'_empty
        exact hFF' (hF_empty.trans (Set.not_nonempty_iff_eq_empty.mp hF'_empty).symm)
      obtain ⟨x, hx⟩ := hF'_nonempty
      have hxF' : x ∈ affineSpan ℝ F' := subset_affineSpan ℝ _ hx
      intro hAff
      have hAff' : affineSpan ℝ F' = ⊥ := by
        simpa [hF_empty] using hAff.symm
      rw [hAff'] at hxF'
      exact AffineSubspace.notMem_bot ℝ (Fin n → ℝ) x hxF'
    · by_cases hF'_empty : F' = ∅
      · have hF_nonempty : F.Nonempty := by
          exact Set.nonempty_iff_ne_empty.mpr hF_empty
        obtain ⟨x, hx⟩ := hF_nonempty
        have hxF : x ∈ affineSpan ℝ F := subset_affineSpan ℝ _ hx
        intro hAff
        have hAff' : affineSpan ℝ F = ⊥ := by
          simpa [hF'_empty] using hAff
        rw [hAff'] at hxF
        exact AffineSubspace.notMem_bot ℝ (Fin n → ℝ) x hxF
      · have hF_nonempty : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
        have hF'_nonempty : F'.Nonempty := Set.nonempty_iff_ne_empty.mpr hF'_empty
        obtain ⟨I, hI⟩ := exists_eq_active_constraint_face_of_isExposed A b F hF hF_nonempty
        obtain ⟨J, hJ⟩ := exists_eq_active_constraint_face_of_isExposed A b F' hF' hF'_nonempty
        by_cases hsub : F ⊆ F'
        · obtain ⟨x, hxF', hxnotF⟩ := Set.not_subset.mp (fun h ↦ hFF' (Set.Subset.antisymm hsub h))
          have hxP : x ∈ primal_feasible_region A b := hF'.subset hxF'
          have hxP' : A *ᵥ x ≤ b := hxP
          have hnot_all : ¬ ∀ j : Fin m, j ∈ I → (A *ᵥ x) j = b j := by
            intro hAll
            apply hxnotF
            rw [hI]
            exact (mem_active_constraint_face_iff).2 ⟨hAll, fun j hj ↦ hxP' j⟩
          push Not at hnot_all
          obtain ⟨j, hjI, hjneq⟩ := hnot_all
          have hjlt : (A *ᵥ x) j < b j := lt_of_le_of_ne (hxP' j) hjneq
          have hFaceHyper :
              F ⊆ {y : Fin n → ℝ | A j ⬝ᵥ y = b j} := by
            intro y hy
            have hyEq :
                (A *ᵥ y) j = b j := by
                  have hyFace : y ∈ active_constraint_face A b I := by
                    simpa [hI] using hy
                  exact (mem_active_constraint_face_iff.mp hyFace).1 j hjI
            simpa [Matrix.mulVec] using hyEq
          have hAffHyper :=
            affineSpan_subset_hyperplane_of_subset (S := F) (c := A j) (δ := b j) hFaceHyper
          have hxAffF' : x ∈ affineSpan ℝ F' := subset_affineSpan ℝ _ hxF'
          have hxNotAffF : x ∉ affineSpan ℝ F := by
            intro hxAffF
            have hxEq : A j ⬝ᵥ x = b j := hAffHyper hxAffF
            have : (A *ᵥ x) j = b j := by simpa [Matrix.mulVec] using hxEq
            exact hjneq this
          intro hAff
          rw [← hAff] at hxAffF'
          exact hxNotAffF hxAffF'
        · obtain ⟨x, hxF, hxnotF'⟩ := Set.not_subset.mp hsub
          have hxP : x ∈ primal_feasible_region A b := hF.subset hxF
          have hxP' : A *ᵥ x ≤ b := hxP
          have hnot_all : ¬ ∀ j : Fin m, j ∈ J → (A *ᵥ x) j = b j := by
            intro hAll
            apply hxnotF'
            rw [hJ]
            exact (mem_active_constraint_face_iff).2 ⟨hAll, fun j hj ↦ hxP' j⟩
          push Not at hnot_all
          obtain ⟨j, hjJ, hjneq⟩ := hnot_all
          have hFaceHyper :
              F' ⊆ {y : Fin n → ℝ | A j ⬝ᵥ y = b j} := by
            intro y hy
            have hyEq :
                (A *ᵥ y) j = b j := by
                  have hyFace : y ∈ active_constraint_face A b J := by
                    simpa [hJ] using hy
                  exact (mem_active_constraint_face_iff.mp hyFace).1 j hjJ
            simpa [Matrix.mulVec] using hyEq
          have hAffHyper :=
            affineSpan_subset_hyperplane_of_subset (S := F') (c := A j) (δ := b j) hFaceHyper
          have hxAffF : x ∈ affineSpan ℝ F := subset_affineSpan ℝ _ hxF
          have hxNotAffF' : x ∉ affineSpan ℝ F' := by
            intro hxAffF'
            have hxEq : A j ⬝ᵥ x = b j := hAffHyper hxAffF'
            have : (A *ᵥ x) j = b j := by simpa [Matrix.mulVec] using hxEq
            exact hjneq this
          intro hAff
          rw [hAff] at hxAffF
          exact hxNotAffF' hxAffF
  · intro hAff hFF'
    exact hAff (congrArg (affineSpan ℝ) hFF')

/-- For strictly nested exposed faces of a polyhedron, the finrank of the smaller affine span's
direction is at most the finrank of the larger direction minus one, using natural subtraction. -/
theorem finrank_direction_affineSpan_le_sub_one_of_ssubset
    (hP : is_polyhedron P) (hF : IsExposed ℝ P F) (hF' : IsExposed ℝ P F') (hFF' : F ⊂ F') :
    Module.finrank ℝ (affineSpan ℝ F).direction ≤
      Module.finrank ℝ (affineSpan ℝ F').direction - 1 := by
  by_cases hF_empty : F = ∅
  · rw [hF_empty]
    have hEmptySpan : affineSpan ℝ (∅ : Set (Fin n → ℝ)) = ⊥ := by
      exact (affineSpan_eq_bot (k := ℝ) (s := (∅ : Set (Fin n → ℝ)))).2 rfl
    rw [hEmptySpan, AffineSubspace.direction_bot]
    rw [finrank_bot]
    exact Nat.zero_le (Module.finrank ℝ (affineSpan ℝ F').direction - 1)
  · have hAff_le : affineSpan ℝ F ≤ affineSpan ℝ F' := affineSpan_mono ℝ hFF'.subset
    have hAff_ne : affineSpan ℝ F ≠ affineSpan ℝ F' :=
      (face_ne_iff_affineSpan_ne hP hF hF').1 hFF'.ne
    have hAff_lt : affineSpan ℝ F < affineSpan ℝ F' := lt_of_le_of_ne hAff_le hAff_ne
    have hF_nonempty : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
    have hAff_nonempty :
        ((affineSpan ℝ F : AffineSubspace ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty := by
      rcases hF_nonempty with ⟨x, hx⟩
      exact ⟨x, subset_affineSpan ℝ F hx⟩
    -- Turn strict affine-span inclusion into strict direction inclusion, then compare finranks.
    have hDir_lt :
        (affineSpan ℝ F).direction < (affineSpan ℝ F').direction :=
      AffineSubspace.direction_lt_of_nonempty
        (k := ℝ)
        (V := Fin n → ℝ)
        (P := Fin n → ℝ)
        (s₁ := affineSpan ℝ F)
        (s₂ := affineSpan ℝ F')
        hAff_lt
        hAff_nonempty
    have hFinrank_lt :
        Module.finrank ℝ (affineSpan ℝ F).direction <
          Module.finrank ℝ (affineSpan ℝ F').direction :=
      Submodule.finrank_lt_finrank_of_lt (K := ℝ) (V := Fin n → ℝ) hDir_lt
    exact Nat.le_pred_of_lt hFinrank_lt

/-- A set is an exposed face of an exposed face `F` of a polyhedron `P` exactly when it is
an exposed face of `P` contained in `F`. -/
theorem isExposed_iff_isExposed_of_subset
    (hP : is_polyhedron P) (hF : IsExposed ℝ P F) :
    IsExposed ℝ F G ↔ IsExposed ℝ P G ∧ G ⊆ F := by
  constructor
  · intro hG
    constructor
    · by_cases hG_empty : G = ∅
      · simpa [hG_empty] using (isExposed_empty : IsExposed ℝ P ∅)
      · rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
        have hG_nonempty : G.Nonempty := Set.nonempty_iff_ne_empty.mpr hG_empty
        have hF_nonempty : F.Nonempty := by
          obtain ⟨x, hx⟩ := hG_nonempty
          exact ⟨x, hG.subset hx⟩
        obtain ⟨I, hI⟩ := exists_eq_active_constraint_face_of_isExposed A b F hF hF_nonempty
        have hG' : IsExposed ℝ (active_constraint_face A b I) G := by
          simpa [hI] using hG
        obtain ⟨J, _, hJ⟩ :=
          exists_ambient_activeConstraintFace_of_face_of_activeConstraintFace
            (A := A) (b := b) (I := I) (G := G) (by simpa [hI] using hF_nonempty) hG' hG_nonempty
        simpa [hJ] using active_constraint_face_isExposed A b J
    · exact hG.subset
  · rintro ⟨hG, hGF⟩
    exact hG.mono hF.subset hGF

/-- Translating a point of an exposed face by an ambient lineality
direction stays inside that exposed face. -/
lemma linealityTranslate_mem_exposedFace
    (P F : Set (Fin n → ℝ))
    (hF_exposed : IsExposed ℝ P F)
    {x0 r : Fin n → ℝ}
    (hx0 : x0 ∈ F)
    (hr : r ∈ linealitySpace ℝ P)
    (a : ℝ) :
    x0 + a • r ∈ F := by
  have hx0P : x0 ∈ P := hF_exposed.subset hx0
  have hminus : x0 - a • r ∈ P := by
    simpa only [sub_eq_add_neg, neg_smul] using (mem_linealitySpace_iff.mp hr) hx0P (-a)
  have hplus : x0 + a • r ∈ P := (mem_linealitySpace_iff.mp hr) hx0P a
  exact hF_exposed.isExtreme.right_mem_of_mem_openSegment hminus hplus hx0
    (mem_openSegment_sub_add (𝕜 := ℝ) x0 (a • r))

/-- An exposed face of the recession cone contains the entire nonnegative ray generated
by any of its points. -/
lemma exposedRecessionFace_contains_ray
    (P R : Set (Fin n → ℝ))
    (hR_exposed : IsExposed ℝ (recessionCone ℝ P) R)
    {r : Fin n → ℝ} (hrR : r ∈ R) :
    Conic.ray ℝ r ⊆ R := by
  have hr_rec : r ∈ recessionCone ℝ P := hR_exposed.subset hrR
  obtain ⟨l, rfl⟩ := hR_exposed ⟨r, hrR⟩
  have hr_max : ∀ z ∈ recessionCone ℝ P, l z ≤ l r := hrR.2
  have hlr_nonneg : 0 ≤ l r := by
    simpa using hr_max 0 (zero_mem_recessionCone (R := ℝ))
  have htwo_nonneg : (0 : ℝ) ≤ 2 := by positivity
  have htwo_mem : (2 : ℝ) • r ∈ recessionCone ℝ P :=
    smul_mem_recessionCone hr_rec htwo_nonneg
  have hlr_nonpos : l r ≤ 0 := by
    have hdouble : (2 : ℝ) * l r ≤ l r := by
      simpa using hr_max ((2 : ℝ) • r) htwo_mem
    linarith
  have hlr_zero : l r = 0 := le_antisymm hlr_nonpos hlr_nonneg
  intro z hz
  rcases (Conic.mem_ray_iff (R := ℝ)).mp hz with ⟨a, ha, rfl⟩
  refine ⟨smul_mem_recessionCone hr_rec ha, ?_⟩
  intro w hw
  calc
    l w ≤ l r := hr_max w hw
    _ = 0 := hlr_zero
    _ = l (a • r) := by simp [hlr_zero]

/-- A one-dimensional exposed face of the recession cone of `P` containing a vector `r`
outside the lineality space of `P` is the ray generated by `r`. -/
theorem exposedRecessionFace_eq_ray_of_finrank_one
    {n : ℕ} (P R : Set (Fin n → ℝ)) {r : Fin n → ℝ}
    (hR_exposed : IsExposed ℝ (recessionCone ℝ P) R)
    (hrR : r ∈ R)
    (hr_not_lineality : r ∉ linealitySpace ℝ P)
    (hR_dim : Module.finrank ℝ (affineSpan ℝ R).direction = 1) :
    R = (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  have hr_ne_zero : r ≠ 0 := by
    intro hr_zero
    apply hr_not_lineality
    simpa [hr_zero] using (zero_mem_linealitySpace : (0 : Fin n → ℝ) ∈ linealitySpace ℝ P)
  have hr_rec : r ∈ recessionCone ℝ P := hR_exposed.subset hrR
  have hray_subset : Conic.ray ℝ r ⊆ R :=
    exposedRecessionFace_contains_ray P R hR_exposed hrR
  apply Set.Subset.antisymm
  · intro z hzR
    have hzeroR : (0 : Fin n → ℝ) ∈ R := hray_subset (Conic.ray_zero_mem (R := ℝ))
    have hr_aff : r ∈ affineSpan ℝ R := subset_affineSpan ℝ R hrR
    have hz_aff : z ∈ affineSpan ℝ R := subset_affineSpan ℝ R hzR
    have hzero_aff : (0 : Fin n → ℝ) ∈ affineSpan ℝ R :=
      subset_affineSpan ℝ R hzeroR
    have hr_dir : r ∈ (affineSpan ℝ R).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hr_aff hzero_aff
    have hz_dir : z ∈ (affineSpan ℝ R).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz_aff hzero_aff
    have hspan_le : ℝ ∙ r ≤ (affineSpan ℝ R).direction :=
      (Submodule.span_singleton_le_iff_mem r _).2 hr_dir
    have hdirection_eq : (affineSpan ℝ R).direction = ℝ ∙ r := by
      symm
      refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
      rw [hR_dim]
      simpa using finrank_span_singleton hr_ne_zero
    have hz_span : z ∈ ℝ ∙ r := by
      rwa [← hdirection_eq]
    rcases Submodule.mem_span_singleton.mp hz_span with ⟨μ, hμ⟩
    have hz_eq : z = μ • r := hμ.symm
    have hμ_nonneg : 0 ≤ μ := by
      by_contra hμ_neg
      have hμ_lt : μ < 0 := lt_of_not_ge hμ_neg
      have hz_rec : z ∈ recessionCone ℝ P := hR_exposed.subset hzR
      have hinv_nonneg : 0 ≤ (-μ)⁻¹ := inv_nonneg.mpr (neg_nonneg.mpr hμ_lt.le)
      have hz_scaled : ((-μ)⁻¹ : ℝ) • z ∈ recessionCone ℝ P :=
        smul_mem_recessionCone hz_rec hinv_nonneg
      have hmul : ((-μ)⁻¹ : ℝ) * μ = -1 := by
        calc
          ((-μ)⁻¹ : ℝ) * μ = (-(μ⁻¹)) * μ := by rw [inv_neg]
          _ = -(μ⁻¹ * μ) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ hμ_lt.ne]
      have hscaled_eq : ((-μ)⁻¹ : ℝ) • z = -r := by
        calc
          ((-μ)⁻¹ : ℝ) • z = ((-μ)⁻¹ : ℝ) • (μ • r) := by rw [hz_eq]
          _ = (((-μ)⁻¹ : ℝ) * μ) • r := by rw [smul_smul]
          _ = -r := by rw [hmul, neg_one_smul]
      have hminus_r : -r ∈ recessionCone ℝ P := hscaled_eq ▸ hz_scaled
      have hr_lineality : r ∈ linealitySpace ℝ P := by
        rw [linealitySpace_eq_recessionCone_inter_neg]
        refine ⟨hr_rec, ?_⟩
        rwa [mem_neg_recessionCone_iff]
      exact hr_not_lineality hr_lineality
    change z ∈ Conic.ray ℝ r
    exact Conic.mem_ray_iff.mpr ⟨μ, hμ_nonneg, hz_eq⟩
  · exact hray_subset

namespace MatrixPolyhedron

/-- For a nonempty equality slice of `primal_feasible_region A b`,
the recession directions are exactly the ambient recession directions annihilated by the
functional defining the slice. -/
lemma mem_recessionCone_faceSet_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {c : Fin n → ℝ}
    {δ : ℝ}
    (hFace_nonempty : (face_set (primal_feasible_region A b) c δ).Nonempty)
    {s : Fin n → ℝ} :
    s ∈ recessionCone ℝ (face_set (primal_feasible_region A b) c δ) ↔
      s ∈ recessionCone ℝ (primal_feasible_region A b) ∧ c ⬝ᵥ s = 0 := by
  obtain ⟨x₀, hx₀_face⟩ := hFace_nonempty
  have hP_nonempty : (primal_feasible_region A b).Nonempty :=
    ⟨x₀, (mem_face_set_iff.mp hx₀_face).1⟩
  constructor
  · intro hs
    have hs_face := (mem_recessionCone_iff.mp hs)
    have hAs_nonpos : A *ᵥ s ≤ 0 := by
      -- Test the recession property of the equality face at the fixed feasible base point `x₀`.
      intro i
      by_contra h_not_le
      have hpos : 0 < (A *ᵥ s) i := lt_of_not_ge h_not_le
      let a : ℝ := (b i - (A *ᵥ x₀) i + 1) / (A *ᵥ s) i
      have hx₀_polyhedron : x₀ ∈ primal_feasible_region A b := (mem_face_set_iff.mp hx₀_face).1
      have hx₀_le : (A *ᵥ x₀) i ≤ b i := hx₀_polyhedron i
      have ha_nonneg : 0 ≤ a := by
        dsimp [a]
        refine div_nonneg ?_ hpos.le
        linarith
      have hxa_face : x₀ + a • s ∈ face_set (primal_feasible_region A b) c δ :=
        hs_face hx₀_face a ha_nonneg
      have hxa_polyhedron : x₀ + a • s ∈ primal_feasible_region A b :=
        (mem_face_set_iff.mp hxa_face).1
      have hrow : (A *ᵥ x₀) i + a * (A *ᵥ s) i ≤ b i := by
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using hxa_polyhedron i
      have ha_mul : a * (A *ᵥ s) i = b i - (A *ᵥ x₀) i + 1 := by
        dsimp [a]
        field_simp [hpos.ne']
      linarith
    have hs_polyhedron : s ∈ recessionCone ℝ (primal_feasible_region A b) := by
      rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
      exact hAs_nonpos
    have hcs_zero : c ⬝ᵥ s = 0 := by
      have hx₁_face : x₀ + s ∈ face_set (primal_feasible_region A b) c δ := by
        simpa using hs_face hx₀_face 1 zero_le_one
      have hx₀_eq : c ⬝ᵥ x₀ = δ := (mem_face_set_iff.mp hx₀_face).2
      have hx₁_eq : c ⬝ᵥ (x₀ + s) = δ := (mem_face_set_iff.mp hx₁_face).2
      calc
        c ⬝ᵥ s = c ⬝ᵥ (x₀ + s) - c ⬝ᵥ x₀ := by
          rw [dotProduct_add]
          ring
        _ = δ - δ := by rw [hx₁_eq, hx₀_eq]
        _ = 0 := by ring
    exact ⟨hs_polyhedron, hcs_zero⟩
  · rintro ⟨hs_polyhedron, hcs_zero⟩
    rw [mem_recessionCone_iff]
    intro x hx a ha
    rw [mem_face_set_iff] at hx ⊢
    constructor
    · -- The ambient recession property preserves feasibility of the polyhedron.
      exact (mem_recessionCone_iff.mp hs_polyhedron) hx.1 a ha
    · -- The annihilation condition keeps the exposing equality fixed along `s`.
      calc
        c ⬝ᵥ (x + a • s) = c ⬝ᵥ x + a * (c ⬝ᵥ s) := by
          simp [dotProduct_add, dotProduct_smul]
        _ = δ + a * 0 := by rw [hx.2, hcs_zero]
        _ = δ := by ring

/-- Once a valid inequality is attained on a nonempty equality face,
that face is the active-constraint face supported on the positive coordinates of some nonnegative
row multiplier. -/
lemma exists_dualSupport_of_nonempty_faceSet
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {β : ℝ}
    (hvalid : is_valid_inequality (primal_feasible_region A b) c β)
    (hFace_nonempty : (face_set (primal_feasible_region A b) c β).Nonempty) :
    ∃ xStar uStar β' J,
      xStar ∈ primal_feasible_region A b ∧
        uStar ∈ dual_feasible_region A c ∧
          β' = c ⬝ᵥ xStar ∧
            J = {j : Fin m | 0 < uStar j} ∧
              xStar ∈ face_set (primal_feasible_region A b) c β' ∧
                IsExposed ℝ (primal_feasible_region A b)
                  (face_set (primal_feasible_region A b) c β') ∧
                face_set (primal_feasible_region A b) c β' = active_constraint_face A b J := by
  have hFace_nonempty' : (face_set (primal_feasible_region A b) c β).Nonempty := hFace_nonempty
  obtain ⟨xStar, hxStar_face⟩ := hFace_nonempty
  obtain ⟨uStar, hu_nonneg, hu_row, hu_beta⟩ :=
    exists_nonneg_multiplier_of_attained_valid_inequality A b c β hvalid hFace_nonempty'
  let J : Set (Fin m) := {j : Fin m | 0 < uStar j}
  have hxStar_primal : xStar ∈ primal_feasible_region A b := by
    exact (mem_face_set_iff.mp hxStar_face).1
  have huStar_dual : uStar ∈ dual_feasible_region A c := by
    rw [mem_dual_feasible_region_iff]
    exact ⟨hu_row, hu_nonneg⟩
  have hFace_exposed : IsExposed ℝ (primal_feasible_region A b) (face_set (primal_feasible_region A b) c β) :=
    isExposed_face_set_of_valid_inequality hvalid
  have hFace_eq :
      face_set (primal_feasible_region A b) c β = active_constraint_face A b J := by
    ext x
    rw [mem_face_set_iff_mem_active_constraint_face_of_support hu_nonneg hu_row hu_beta]
  refine ⟨xStar, uStar, β, J, hxStar_primal, huStar_dual, ?_, rfl, hxStar_face, hFace_exposed,
    hFace_eq⟩
  exact (mem_face_set_iff.mp hxStar_face).2.symm

/-- An equality face of `primal_feasible_region A b` is itself a
polyhedron. -/
lemma isPolyhedron_faceSet
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ) :
    is_polyhedron (face_set (primal_feasible_region A b) c δ) := by
  let B : Matrix (Fin (m + 2)) (Fin n) ℝ :=
    fun i j ↦ Fin.cases (c j) (fun i' ↦ Fin.cases (-c j) (fun i'' ↦ A i'' j) i') i
  let d : Fin (m + 2) → ℝ :=
    fun i ↦ Fin.cases δ (fun i' ↦ Fin.cases (-δ) b i') i
  refine is_polyhedron_iff.mpr ⟨m + 2, B, d, ?_⟩
  ext x
  rw [mem_face_set_iff]
  constructor
  · rintro ⟨hxP, hxEq⟩
    have hxEq_sum : ∑ j : Fin n, c j * x j = δ := by
      simpa [dotProduct] using hxEq
    -- Add the two inequalities `c ⬝ᵥ x ≤ δ` and `-c ⬝ᵥ x ≤ -δ` to the original system.
    change B *ᵥ x ≤ d
    intro i
    cases i using Fin.cases with
    | zero =>
        -- The first augmented row is exactly the exposing inequality `c ⬝ᵥ x ≤ δ`.
        simpa [B, d, Matrix.mulVec, dotProduct] using hxEq_sum.le
    | succ i =>
        cases i using Fin.cases with
        | zero =>
            -- The second augmented row is the negated exposing inequality.
            have hneg_sum : ∑ j : Fin n, (-c j) * x j ≤ -δ := by
              have hneg_eq : ∑ j : Fin n, (-c j) * x j = -δ := by
                calc
                  ∑ j : Fin n, (-c j) * x j = ∑ j : Fin n, -(c j * x j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
                  _ = -(∑ j : Fin n, c j * x j) := by
                    rw [Finset.sum_neg_distrib]
                  _ = -δ := by rw [hxEq_sum]
              exact hneg_eq.le
            simpa only [B, d, Matrix.mulVec, dotProduct, Fin.cases_succ, Fin.cases_zero]
              using hneg_sum
        | succ i =>
            simpa [B, d, Matrix.mulVec, dotProduct] using hxP i
  · intro hxB
    refine ⟨?_, ?_⟩
    · -- The tail rows of the augmented system are exactly the original inequalities `A *ᵥ x ≤ b`.
      intro i
      simpa [B, d, Matrix.mulVec, dotProduct] using hxB i.succ.succ
    · -- The first two added rows force the exposing functional to hold at equality.
      have hupper_sum : ∑ j : Fin n, c j * x j ≤ δ := by
        simpa [B, d, Matrix.mulVec, dotProduct] using hxB 0
      have hlower_sum : δ ≤ ∑ j : Fin n, c j * x j := by
        have hneg_sum : ∑ j : Fin n, (-c j) * x j ≤ -δ := by
          simpa only [B, d, Matrix.mulVec, dotProduct, Fin.cases_succ, Fin.cases_zero]
            using hxB (Fin.succ 0)
        have hneg_sum' : -(∑ j : Fin n, c j * x j) ≤ -δ := by
          calc
            -(∑ j : Fin n, c j * x j) = ∑ j : Fin n, (-c j) * x j := by
              calc
                -(∑ j : Fin n, c j * x j) = ∑ j : Fin n, -(c j * x j) := by
                  rw [Finset.sum_neg_distrib]
                _ = ∑ j : Fin n, (-c j) * x j := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ ≤ -δ := hneg_sum
        linarith
      have hxEq_sum : ∑ j : Fin n, c j * x j = δ := by
        linarith
      simpa [dotProduct] using hxEq_sum

/-- The active-constraint face of a finite real matrix system is a polyhedron,
including when it is empty. -/
lemma isPolyhedron_activeConstraintFace
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin m))
    : is_polyhedron (active_constraint_face A b I) := by
  rw [active_constraint_face_eq_polyhedronAux]
  exact ⟨m + m, activeConstraintFaceMatrix A I, activeConstraintFaceRhs b I, rfl⟩

end MatrixPolyhedron
