/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinimalFace
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCharacterization
import ReasLib.Optimization.Constraints.ExposedFace.Facet
import Mathlib.Tactic.Push

/-!
# Dimensions of exposed faces of matrix polyhedra

In a nonempty exposed face of a real matrix polyhedron, every dimension
between the ambient lineality dimension and the affine dimension of
the face occurs as the dimension of a nonempty exposed subface.
Above the lineality dimension one can descend through a codimension-one
exposed subface. At the lineality dimension one obtains a minimal face,
so every nonempty exposed face contains a minimal face of the polyhedron.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.10.
-/

open scoped Matrix

public section

variable {m n : ℕ}

/-- A nonempty exposed face of a real matrix polyhedron that is not minimal contains a
proper nonempty exposed subface obtained by activating an additional non-universal row. -/
lemma exists_proper_exposed_subface_of_nonminimal_exposed_face
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (G : Set (Fin n → ℝ))
    (hG_nonempty : G.Nonempty)
    (hG_exposed : IsExposed ℝ (primal_feasible_region A b) G)
    (hG_not_minimal : ¬ IsMinimalFaceOf ℝ (primal_feasible_region A b) G) :
    ∃ H : Set (Fin n → ℝ),
      H.Nonempty ∧
        IsExposed ℝ (primal_feasible_region A b) H ∧
          H ⊂ G := by
  classical
  obtain ⟨I0, hG_eq⟩ := exists_eq_active_constraint_face_of_isExposed A b G hG_exposed hG_nonempty
  let U : Set (Fin m) := {i : Fin m | ∀ y ∈ G, (A *ᵥ y) i = b i}
  have hnot_minimal_witness :
      ¬ ∀ H : Set (Fin n → ℝ),
        H.Nonempty →
          IsExtreme ℝ (primal_feasible_region A b) H →
            H ⊆ G → G ⊆ H := by
    intro hminimal
    exact hG_not_minimal <|
      (isMinimalFaceOf_iff (𝕜 := ℝ) (P := primal_feasible_region A b) (F := G)).2
        ⟨hG_nonempty, hG_exposed.isExtreme, fun H hH_nonempty hH_extreme hHG ↦
          hminimal H hH_nonempty hH_extreme hHG⟩
  push Not at hnot_minimal_witness
  obtain ⟨H, hH_nonempty, hH_extreme, hHG, hG_not_subset_H⟩ := hnot_minimal_witness
  obtain ⟨x, hxH⟩ := hH_nonempty
  have hxG : x ∈ G := hHG hxH
  have hH_extreme_in_G : IsExtreme ℝ G H := by
    -- Restrict the ambient extremality to the currently exposed face `G`.
    exact hH_extreme.mono hG_exposed.isExtreme.subset hHG
  by_cases hx_strict : ∀ j : Fin m, j ∉ U → (A *ᵥ x) j < b j
  · have hG_subset_H :
        G ⊆ H :=
      active_constraint_face_subset_of_extreme_mem_strict_point
        A b G H I0 U hG_eq rfl hH_extreme_in_G hxH hx_strict
    exact False.elim (hG_not_subset_H hG_subset_H)
  · have hI0_subset_U : I0 ⊆ U := by
      intro i hiI
      have hi_universal : ∀ y ∈ G, (A *ᵥ y) i = b i := by
        intro y hyG
        have hy_face : y ∈ active_constraint_face A b I0 := by
          simpa [hG_eq] using hyG
        exact (mem_active_constraint_face_iff.mp hy_face).1 i hiI
      simpa [U] using hi_universal
    push Not at hx_strict
    obtain ⟨j, hj_notU, hj_not_lt⟩ := hx_strict
    have hx_face : x ∈ active_constraint_face A b I0 := by
      simpa [hG_eq] using hxG
    have hj_notI0 : j ∉ I0 := by
      intro hjI
      exact hj_notU (hI0_subset_U hjI)
    have hx_le_j : (A *ᵥ x) j ≤ b j :=
      (mem_active_constraint_face_iff.mp hx_face).2 j hj_notI0
    have hx_eq_j : (A *ᵥ x) j = b j := by
      exact le_antisymm hx_le_j hj_not_lt
    have hx_insert : x ∈ active_constraint_face A b (insert j I0) := by
      -- The first row that is tight at `x` but not universal on `G` cuts out the next face.
      refine (mem_active_constraint_face_iff).2 ?_
      constructor
      · intro i hi_insert
        by_cases hij : i = j
        · simpa [hij] using hx_eq_j
        · have hiI0 : i ∈ I0 := by
            simpa [hij] using hi_insert
          exact (mem_active_constraint_face_iff.mp hx_face).1 i hiI0
      · intro i hi_insert
        have hiI0 : i ∉ I0 := by
          intro hiI
          exact hi_insert (by simp [hiI])
        exact (mem_active_constraint_face_iff.mp hx_face).2 i hiI0
    have hj_not_universal : ¬ ∀ y ∈ G, (A *ᵥ y) j = b j := by
      simpa [U] using hj_notU
    have hproper :
        active_constraint_face A b (insert j I0) ⊂ G :=
      active_constraint_face_insert_ssubset_of_not_universally_active
        A b G I0 j hG_eq hj_not_universal
    exact
      ⟨active_constraint_face A b (insert j I0), ⟨x, hx_insert⟩,
        active_constraint_face_isExposed A b (insert j I0), hproper⟩

/-- A nonempty exposed face of a real matrix polyhedron whose affine dimension exceeds the
ambient lineality dimension contains a nonempty exposed codimension-one subface. -/
lemma exists_exposed_subface_of_pred_finrank_of_lineality_lt
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (G : Set (Fin n → ℝ))
    (hG_nonempty : G.Nonempty)
    (hG_exposed : IsExposed ℝ (primal_feasible_region A b) G)
    (hLinealityLt :
      Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) <
        Module.finrank ℝ (affineSpan ℝ G).direction) :
    ∃ H : Set (Fin n → ℝ),
      H.Nonempty ∧
        IsExposed ℝ (primal_feasible_region A b) H ∧
          H ⊆ G ∧
            Module.finrank ℝ (affineSpan ℝ H).direction + 1 =
              Module.finrank ℝ (affineSpan ℝ G).direction := by
  classical
  let P : Set (Fin n → ℝ) := primal_feasible_region A b
  have hP_polyhedron : is_polyhedron P := by
    exact ⟨m, A, b, rfl⟩
  have hG_not_minimal : ¬ IsMinimalFaceOf ℝ P G := by
    intro hG_minimal
    obtain ⟨x0, hx0G⟩ := hG_nonempty
    have hG_translate :
        G = (AffineSubspace.mk' x0 (linealitySubmodule ℝ P) : Set (Fin n → ℝ)) :=
      minimalFace_eq_point_translate_linealitySubmodule A b G hG_minimal x0 hx0G
    have hG_dim :
        Module.finrank ℝ (affineSpan ℝ G).direction =
          Module.finrank ℝ (linealitySubmodule ℝ P) := by
      rw [hG_translate, AffineSubspace.affineSpan_coe, AffineSubspace.direction_mk']
    have hG_dim' :
        Module.finrank ℝ (affineSpan ℝ G).direction =
          Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) := by
      simpa [P] using hG_dim
    omega
  obtain ⟨H0, hH0_nonempty, hH0_exposed, hH0_ssubset⟩ :=
    exists_proper_exposed_subface_of_nonminimal_exposed_face
      A b G hG_nonempty hG_exposed hG_not_minimal
  obtain ⟨I0, hG_eq⟩ := exists_eq_active_constraint_face_of_isExposed A b G hG_exposed hG_nonempty
  let A' : Matrix (Fin (m + m)) (Fin n) ℝ := activeConstraintFaceMatrix A I0
  let b' : Fin (m + m) → ℝ := activeConstraintFaceRhs b I0
  have hG_aux_eq : primal_feasible_region A' b' = G := by
    rw [hG_eq]
    exact (active_constraint_face_eq_polyhedronAux A b I0).symm
  have hG_polyhedron : is_polyhedron G := by
    -- Repackage the exposed face `G` as the auxiliary polyhedron that cuts out its active rows.
    rw [← hG_aux_eq]
    exact ⟨m + m, A', b', rfl⟩
  have hH0_local : IsExposed ℝ G H0 := by
    -- A face of the ambient polyhedron contained in `G` is exactly a face of the polyhedron `G`.
    exact (isExposed_iff_isExposed_of_subset hP_polyhedron hG_exposed).2
      ⟨hH0_exposed, hH0_ssubset.subset⟩
  have hH0_proper_local : is_proper_face G H0 := by
    exact (is_proper_face_iff).2 ⟨hH0_local, hH0_nonempty, hH0_ssubset⟩
  obtain ⟨H, hH_facet_local, hH0H⟩ :=
    exists_is_facet_superset_of_is_proper_face hG_polyhedron hH0_proper_local
  have hH_proper_local : is_proper_face G H := is_facet_to_is_proper_face hH_facet_local
  rcases is_proper_face_iff.mp hH_proper_local with ⟨hH_local, hH_nonempty, hH_ssubset⟩
  have hH_ambient_pair :
      IsExposed ℝ P H ∧ H ⊆ G :=
    (isExposed_iff_isExposed_of_subset hP_polyhedron hG_exposed).1 hH_local
  have hG_nonempty_aux :
      (primal_feasible_region A' b').Nonempty := by
    simpa [hG_aux_eq] using hG_nonempty
  have hH_local_aux :
      IsExposed ℝ (primal_feasible_region A' b') H := by
    simpa [hG_aux_eq] using hH_local
  have hH_facet_aux :
      is_facet (primal_feasible_region A' b') H := by
    simpa [hG_aux_eq] using hH_facet_local
  have hH_codim :
      Module.finrank ℝ (affineSpan ℝ H).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ G).direction := by
    -- The local facet theorem computes codimension one inside the exposed face `G`.
    have hAux_codim :
        Module.finrank ℝ (affineSpan ℝ H).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A' b')).direction := by
      exact
        ((is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
            A' b' hG_nonempty_aux H hH_local_aux).mp hH_facet_aux).2
    rw [← hG_aux_eq]
    exact hAux_codim
  exact ⟨H, hH_nonempty, hH_ambient_pair.1, hH_ambient_pair.2, hH_codim⟩

/-- Inside any nonempty exposed face of the ambient polyhedron, every
dimension between the ambient lineality dimension and the face dimension is realized by a nonempty
exposed subface. -/
lemma exists_nonempty_face_of_finrank_between_lineality_and_exposed_face
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (G : Set (Fin n → ℝ))
    (hG_nonempty : G.Nonempty)
    (hG_exposed : IsExposed ℝ (primal_feasible_region A b) G)
    (k : ℕ)
    (hk_lineality : Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) ≤ k)
    (hkG : k ≤ Module.finrank ℝ (affineSpan ℝ G).direction) :
    ∃ F : Set (Fin n → ℝ),
      F.Nonempty ∧
        IsExposed ℝ (primal_feasible_region A b) F ∧
          F ⊆ G ∧
            Module.finrank ℝ (affineSpan ℝ F).direction = k := by
  classical
  let P : Set (Fin n → ℝ) := primal_feasible_region A b
  let ldim : ℕ := Module.finrank ℝ (linealitySubmodule ℝ P)
  -- Recurse on the current face dimension, dropping one dimension at a time through a facet.
  refine
    Nat.strong_induction_on
      (p := fun d : ℕ ↦
        ∀ G' : Set (Fin n → ℝ),
          G'.Nonempty →
            IsExposed ℝ P G' →
              Module.finrank ℝ (affineSpan ℝ G').direction = d →
                ldim ≤ k →
                  k ≤ d →
                    ∃ F : Set (Fin n → ℝ),
                      F.Nonempty ∧
                        IsExposed ℝ P F ∧
                          F ⊆ G' ∧
                            Module.finrank ℝ (affineSpan ℝ F).direction = k)
      (Module.finrank ℝ (affineSpan ℝ G).direction) ?_
      G hG_nonempty (by simpa [P] using hG_exposed) rfl (by simpa [ldim, P] using hk_lineality) hkG
  intro d ih G' hG'_nonempty hG'_exposed hG'_dim hk_lineality' hkG'
  by_cases hkd : k = d
  · have hG'_target :
        Module.finrank ℝ (affineSpan ℝ G').direction = k := by
      omega
    exact ⟨G', hG'_nonempty, hG'_exposed, Set.Subset.rfl, hG'_target⟩
  · have hklt : k < d := by
      omega
    have hLinealityLt_d : ldim < d := lt_of_le_of_lt hk_lineality' hklt
    have hLinealityLt :
        Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) <
          Module.finrank ℝ (affineSpan ℝ G').direction := by
      simpa [ldim, P, hG'_dim] using hLinealityLt_d
    obtain ⟨H, hH_nonempty, hH_exposed, hHG, hH_dim⟩ :=
      exists_exposed_subface_of_pred_finrank_of_lineality_lt
        A b G' hG'_nonempty (by simpa [P] using hG'_exposed) hLinealityLt
    have hH_dim_eq :
        Module.finrank ℝ (affineSpan ℝ H).direction = d - 1 := by
      omega
    have hH_dim_lt : Module.finrank ℝ (affineSpan ℝ H).direction < d := by
      omega
    have hkH : k ≤ d - 1 := by
      omega
    obtain ⟨F, hF_nonempty, hF_exposed, hFH, hF_dim⟩ :=
      ih (d - 1) (by omega)
        H hH_nonempty hH_exposed hH_dim_eq hk_lineality' hkH
    exact ⟨F, hF_nonempty, hF_exposed, Set.Subset.trans hFH hHG, hF_dim⟩

/-- In a nonempty real matrix polyhedron, every dimension from the lineality dimension
to the affine dimension of the polyhedron is realized by a nonempty exposed face. -/
theorem exists_nonempty_face_of_finrank_between_linealitySpace_and_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (k : ℕ)
    (hk_lineality : Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) ≤ k)
    (hk_polyhedron : k ≤ Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction) :
    ∃ F : Set (Fin n → ℝ),
      F.Nonempty ∧
        IsExposed ℝ (primal_feasible_region A b) F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = k := by
  -- The argument descends through facets from the ambient polyhedron until the requested
  -- dimension is reached, stopping at the lineality dimension.
  obtain ⟨F, hF_nonempty, hF_exposed, -, hF_dim⟩ :=
    exists_nonempty_face_of_finrank_between_lineality_and_exposed_face
      A b (primal_feasible_region A b) hP_nonempty (IsExposed.refl (primal_feasible_region A b))
      k hk_lineality hk_polyhedron
  exact ⟨F, hF_nonempty, hF_exposed, hF_dim⟩

/-- Every nonempty exposed face of a polyhedron contains a minimal face of the polyhedron. -/
theorem is_polyhedron.exists_minimalFace_subset
    {P E : Set (Fin n → ℝ)}
    (hP : is_polyhedron P) (hE : IsExposed ℝ P E) (hE_nonempty : E.Nonempty) :
    ∃ F : Set (Fin n → ℝ), IsMinimalFaceOf ℝ P F ∧ F ⊆ E := by
  have hlineality : linealitySubmodule ℝ E = linealitySubmodule ℝ P := by
    ext r
    rw [mem_linealitySubmodule_iff, mem_linealitySubmodule_iff,
      linealitySpace_eq_of_nonempty_face hP hE hE_nonempty]
  have hdim : Module.finrank ℝ (linealitySubmodule ℝ P) ≤
      Module.finrank ℝ (affineSpan ℝ E).direction := by
    rw [← hlineality]
    exact Submodule.finrank_mono (linealitySubmodule_le_direction_of_nonempty_set hE_nonempty)
  obtain ⟨m, A, b, rfl⟩ := is_polyhedron_iff.mp hP
  obtain ⟨F, hF_nonempty, hF, hFE, hF_dim⟩ :=
    exists_nonempty_face_of_finrank_between_lineality_and_exposed_face A b E hE_nonempty hE
      (Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b))) le_rfl hdim
  exact ⟨F, minimal_face_of_exposed_face_finrank_eq_linealitySubmodule _ F
    ⟨m, A, b, rfl⟩ hF_nonempty hF hF_dim, hFE⟩

/-- Every nonempty polyhedron contains a minimal face. -/
theorem is_polyhedron.exists_minimalFace
    {P : Set (Fin n → ℝ)} (hP : is_polyhedron P) (hP_nonempty : P.Nonempty) :
    ∃ F : Set (Fin n → ℝ), IsMinimalFaceOf ℝ P F := by
  obtain ⟨F, hF, _⟩ := hP.exists_minimalFace_subset (IsExposed.refl P) hP_nonempty
  exact ⟨F, hF⟩
