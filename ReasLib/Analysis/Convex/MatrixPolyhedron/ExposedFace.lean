module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Push
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints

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
