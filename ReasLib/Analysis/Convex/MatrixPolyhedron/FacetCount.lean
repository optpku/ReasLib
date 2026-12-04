module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.LinearProgramming.ImplicitEquality
public import ReasLib.Optimization.LinearProgramming.RowRestriction
public import Mathlib.Data.Set.Card
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.LinearAlgebra.Dual.Kernel
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.PolytopeFaces
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExposedFace
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCharacterization
import Mathlib.Data.Fintype.Powerset

/-!
# Counting facets and exposed faces by matrix rows

Every facet of a nonempty real matrix polyhedron is the equality face
of a single defining row, so the number of facets is bounded by the
number of rows. If every row that is not an implicit equality is
irredundant, the number of such rows also gives a lower bound on the
number of facets.

A nonempty exposed face is determined by the nonimplicit rows tight
throughout the face. With `k` such rows in the system, this yields
at most `2 ^ k` nonempty exposed faces.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.9.
-/

open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace MatrixPolyhedron

/-- The singleton row face of `primal_feasible_region A b` is the feasible set
where row `j` is tight. -/
def rowFace
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m) :
    Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ∈ primal_feasible_region A b ∧ (A *ᵥ x) j = b j}

/-- Membership in `rowFace A b j` means feasibility together with
equality in row `j`. -/
theorem mem_rowFace_iff
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {j : Fin m}
    {x : Fin n → ℝ} :
    x ∈ rowFace A b j ↔ x ∈ primal_feasible_region A b ∧ (A *ᵥ x) j = b j :=
  Iff.rfl

/-- The single-row active face is the canonical equality face cut out by
the `j`th row inequality. -/
lemma rowFace_eq_face_set
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m) :
    rowFace A b j = face_set (primal_feasible_region A b) (A j) (b j) := by
  ext x
  rw [mem_rowFace_iff, mem_face_set_iff]
  constructor
  · rintro ⟨hxP, hxj⟩
    refine ⟨hxP, ?_⟩
    simpa [Matrix.mulVec, dotProduct] using hxj
  · rintro ⟨hxP, hxj⟩
    refine ⟨hxP, ?_⟩
    simpa [Matrix.mulVec, dotProduct] using hxj

/-- The row-evaluation face `rowFace A b j` is exposed by the
`j`th row functional. -/
lemma rowFace_isExposed
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m) :
    IsExposed ℝ (primal_feasible_region A b) (rowFace A b j) := by
  -- The row functional exposes its equality section.
  rw [rowFace_eq_face_set]
  apply isExposed_face_set_of_valid_inequality
  rw [is_valid_inequality_iff]
  intro x hx
  exact ((mem_primal_feasible_region_iff A b x).mp hx) j

/-- Every codimension-one exposed face of `primal_feasible_region A b` is cut
out by one remaining row. -/
lemma exists_eq_rowFace_of_isFacetOf
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : (primal_feasible_region A b).Nonempty)
    (F : Set (Fin n → ℝ))
    (hF : IsFacetOf (primal_feasible_region A b) F) :
    ∃ j : {j // j ∈ remaining_inequality_indices A b},
      F = rowFace A b j.1 := by
  classical
  rcases isFacetOf_iff.mp hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  obtain ⟨x0, hx0F⟩ := hF_nonempty
  have hF_nonempty' : F.Nonempty := ⟨x0, hx0F⟩
  have hx0P : x0 ∈ primal_feasible_region A b := hF_exposed.subset hx0F
  obtain ⟨c, δ, hvalid, hF_eq_face⟩ :=
    IsExposed.exists_eq_face_set_of_nonempty hF_exposed hF_nonempty'
  have hx0eq : c ⬝ᵥ x0 = δ := by
    have hx0Face : x0 ∈ face_set (primal_feasible_region A b) c δ := by
      simpa [hF_eq_face] using hx0F
    exact (mem_face_set_iff.mp hx0Face).2
  obtain ⟨u, hu_nonneg, hu_row, hub_le⟩ :=
    (is_valid_inequality.iff_exists_nonneg_row_multiplier A b c δ h_nonempty).mp hvalid
  have hub_eq : u ⬝ᵥ b = δ := by
    have hdelta_le : δ ≤ u ⬝ᵥ b := by
      calc
        δ = c ⬝ᵥ x0 := hx0eq.symm
        _ = (u ᵥ* A) ⬝ᵥ x0 := by rw [← hu_row]
        _ = u ⬝ᵥ (A *ᵥ x0) := by rw [← Matrix.dotProduct_mulVec]
        _ ≤ u ⬝ᵥ b := by
              exact dotProduct_le_dotProduct_of_nonneg_left hx0P hu_nonneg
    exact le_antisymm hub_le hdelta_le
  have hpos_row :
      ∃ j : Fin m, 0 < u j ∧ j ∈ remaining_inequality_indices A b := by
    by_contra hno
    have hall_implicit :
        ∀ j : Fin m, 0 < u j → is_implicit_equality A b j := by
      intro j hj
      by_contra hj_not
      exact hno ⟨j, hj, (mem_remaining_inequality_indices_iff A b j).2 hj_not⟩
    have hall_eq :
        ∀ y ∈ primal_feasible_region A b, c ⬝ᵥ y = δ := by
      intro y hy
      calc
        c ⬝ᵥ y = (u ᵥ* A) ⬝ᵥ y := by rw [hu_row]
        _ = u ⬝ᵥ (A *ᵥ y) := by rw [← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ b := by
              rw [dotProduct]
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hi_pos : 0 < u i
              · have hi_eq : (A *ᵥ y) i = b i := hall_implicit i hi_pos hy
                rw [hi_eq]
              · have hi_zero : u i = 0 := by
                  exact le_antisymm (le_of_not_gt hi_pos) (hu_nonneg i)
                simp [hi_zero]
        _ = δ := hub_eq
    have hF_eq_poly : F = primal_feasible_region A b := by
      apply Set.Subset.antisymm hF_exposed.subset
      intro y hy
      rw [hF_eq_face, mem_face_set_iff]
      exact ⟨hy, hall_eq y hy⟩
    have hcollapse :
        Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction := by
      have hcollapse' := hF_codim
      rw [hF_eq_poly] at hcollapse'
      exact hcollapse'
    omega
  rcases hpos_row with ⟨j, hj_pos, hj_remaining⟩
  have hF_subset_row :
      F ⊆ rowFace A b j := by
    intro x hxF
    have hxFace : x ∈ face_set (primal_feasible_region A b) c δ := by
      simpa [hF_eq_face] using hxF
    have hxP : x ∈ primal_feasible_region A b := (mem_face_set_iff.mp hxFace).1
    have hx_eqδ : c ⬝ᵥ x = δ := (mem_face_set_iff.mp hxFace).2
    have hsum_zero : ∑ i : Fin m, u i * (b i - (A *ᵥ x) i) = 0 := by
      calc
        ∑ i : Fin m, u i * (b i - (A *ᵥ x) i)
            = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ x) := by
                simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
        _ = δ - c ⬝ᵥ x := by
              rw [hub_eq, ← hu_row, ← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hx_eqδ, sub_self]
    have hterm_zero :
        ∀ i : Fin m, u i * (b i - (A *ᵥ x) i) = 0 := by
      have hzero_on_univ :
          ∀ i ∈ (Finset.univ : Finset (Fin m)), u i * (b i - (A *ᵥ x) i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ ↦ mul_nonneg (hu_nonneg i) (sub_nonneg.mpr (hxP i)))).1 hsum_zero
      intro i
      exact hzero_on_univ i (Finset.mem_univ i)
    have hj_eq : (A *ᵥ x) j = b j := by
      have hprod_zero : u j * (b j - (A *ᵥ x) j) = 0 := hterm_zero j
      have hgap_zero : b j - (A *ᵥ x) j = 0 := by
        exact (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hj_pos)
      linarith
    exact ⟨hxP, hj_eq⟩
  have hx0Row : x0 ∈ rowFace A b j := hF_subset_row hx0F
  obtain ⟨xP, hxP, hxP_lt⟩ :=
    exists_mem_polyhedron_le_set_lt_of_mem_remaining_inequality_indices A b j hj_remaining
  let D : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ (primal_feasible_region A b)).direction
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductEquiv ℝ _) (A j)
  let Lc : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductEquiv ℝ _) c
  have hrow_subset_poly : rowFace A b j ⊆ primal_feasible_region A b := by
    intro x hx
    exact (mem_rowFace_iff.mp hx).1
  have hrow_aff_le :
      affineSpan ℝ (rowFace A b j) ≤ affineSpan ℝ (primal_feasible_region A b) :=
    affineSpan_mono ℝ hrow_subset_poly
  have hrow_dir_le :
      (affineSpan ℝ (rowFace A b j)).direction ≤ D ⊓ LinearMap.ker L := by
    have hlevel_row :
        ∀ ⦃x : Fin n → ℝ⦄, x ∈ rowFace A b j → L x = b j := by
      intro x hx
      simpa only [L, dotProductEquiv_apply_apply, Matrix.mulVec] using hx.2
    intro v hv
    refine ⟨?_, ?_⟩
    · exact (AffineSubspace.direction_le hrow_aff_le) hv
    · exact (LinearMap.affineSpan_direction_le_ker_of_eq_on L hlevel_row) hv
  have hx0_affP : x0 ∈ affineSpan ℝ (primal_feasible_region A b) := subset_affineSpan ℝ _ hx0P
  have hxP_affP : xP ∈ affineSpan ℝ (primal_feasible_region A b) := subset_affineSpan ℝ _ hxP
  let gap : ℝ := b j - (A *ᵥ xP) j
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    linarith
  let w : Fin n → ℝ := gap⁻¹ • (x0 - xP)
  have hwD : w ∈ D := by
    dsimp [D, w]
    exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hx0_affP hxP_affP)
  have hw_eval : L w = 1 := by
    have hx0_eval : L x0 = b j := by
      simpa only [L, dotProductEquiv_apply_apply, Matrix.mulVec] using hx0Row.2
    have hxP_eval : L xP = (A *ᵥ xP) j := by
      simp [L, Matrix.mulVec, dotProduct]
    calc
      L w = gap⁻¹ * L (x0 - xP) := by
            simp [L, w]
      _ = gap⁻¹ * (L x0 - L xP) := by
            rw [LinearMap.map_sub]
      _ = gap⁻¹ * gap := by
            rw [hx0_eval, hxP_eval]
      _ = 1 := by
            field_simp [hgap_pos.ne']
  have hcodim_ker :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
    exact submodule_finrank_inf_ker_add_one_of_eval_one D L hwD hw_eval
  have hF_aff_le :
      affineSpan ℝ F ≤ affineSpan ℝ (rowFace A b j) :=
    affineSpan_mono ℝ hF_subset_row
  have hF_dir_le :
      (affineSpan ℝ F).direction ≤ (affineSpan ℝ (rowFace A b j)).direction := by
    exact AffineSubspace.direction_le hF_aff_le
  have hF_codim' :
      Module.finrank ℝ ↥((affineSpan ℝ F).direction) + 1 =
        Module.finrank ℝ ↥D := by
    simpa [D] using hF_codim
  have hdir_finrank_eq :
      Module.finrank ℝ (affineSpan ℝ F).direction =
        Module.finrank ℝ (affineSpan ℝ (rowFace A b j)).direction := by
    have hF_le :
        Module.finrank ℝ ↥((affineSpan ℝ F).direction) ≤
          Module.finrank ℝ ↥((affineSpan ℝ (rowFace A b j)).direction) :=
      Submodule.finrank_mono hF_dir_le
    have hrow_le :
        Module.finrank ℝ ↥((affineSpan ℝ (rowFace A b j)).direction) ≤
          Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) :=
      Submodule.finrank_mono hrow_dir_le
    omega
  have hdir_eq :
      (affineSpan ℝ F).direction =
        (affineSpan ℝ (rowFace A b j)).direction := by
    exact Submodule.eq_of_le_of_finrank_eq hF_dir_le hdir_finrank_eq
  have hlevel_F :
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ F → Lc x = δ := by
    intro x hx
    have hxFace : x ∈ face_set (primal_feasible_region A b) c δ := by
      simpa [hF_eq_face] using hx
    simpa [Lc, dotProductEquiv_apply_apply] using (mem_face_set_iff.mp hxFace).2
  have hF_dir_ker :
      (affineSpan ℝ F).direction ≤ LinearMap.ker Lc := by
    exact LinearMap.affineSpan_direction_le_ker_of_eq_on Lc hlevel_F
  have hrow_subset_F :
      rowFace A b j ⊆ F := by
    intro x hxRow
    have hxRow_aff : x ∈ affineSpan ℝ (rowFace A b j) := subset_affineSpan ℝ _ hxRow
    have hx0Row_aff : x0 ∈ affineSpan ℝ (rowFace A b j) := subset_affineSpan ℝ _ hx0Row
    have hx_vsub_row :
        x -ᵥ x0 ∈ (affineSpan ℝ (rowFace A b j)).direction :=
      AffineSubspace.vsub_mem_direction hxRow_aff hx0Row_aff
    have hx_vsub_F :
        x -ᵥ x0 ∈ (affineSpan ℝ F).direction := by
      simpa [hdir_eq] using hx_vsub_row
    have hx_zero : Lc (x - x0) = 0 := hF_dir_ker hx_vsub_F
    have hx0_level : Lc x0 = δ := by
      simpa [Lc, dotProductEquiv_apply_apply] using hx0eq
    have hlx : Lc x = δ := by
      have hsub_zero : Lc x - Lc x0 = 0 := by
        simpa [LinearMap.map_sub] using hx_zero
      linarith
    rw [hF_eq_face, mem_face_set_iff]
    refine ⟨hxRow.1, ?_⟩
    simpa [Lc, dotProductEquiv_apply_apply] using hlx
  refine ⟨⟨j, hj_remaining⟩, ?_⟩
  exact Set.Subset.antisymm hF_subset_row hrow_subset_F

/-- For a nonempty real matrix feasible region with `m` rows, there are at most `m`
nonempty exposed faces of relative affine codimension one. -/
lemma facetCount_le_rowCount
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : (primal_feasible_region A b).Nonempty) :
    {F : Set (Fin n → ℝ) | IsFacetOf (primal_feasible_region A b) F}.ncard ≤ m := by
  classical
  let rowFacet : {j // j ∈ remaining_inequality_indices A b} → Set (Fin n → ℝ) :=
    fun j ↦ rowFace A b j.1
  have hsubset :
      {F : Set (Fin n → ℝ) | IsFacetOf (primal_feasible_region A b) F} ⊆ Set.range rowFacet := by
    intro F hF
    rcases exists_eq_rowFace_of_isFacetOf A b h_nonempty F hF with
      ⟨j, hj⟩
    -- Each facet coincides with the face where one remaining row becomes tight.
    exact ⟨j, hj.symm⟩
  have hrowFacet_finite : (Set.range rowFacet).Finite := Set.finite_range rowFacet
  have hrange_le :
      (Set.range rowFacet).ncard ≤ Fintype.card {j // j ∈ remaining_inequality_indices A b} := by
    calc
      (Set.range rowFacet).ncard
          = (rowFacet '' (Set.univ : Set {j // j ∈ remaining_inequality_indices A b})).ncard := by
            rw [Set.image_univ]
      _ ≤ (Set.univ : Set {j // j ∈ remaining_inequality_indices A b}).ncard := by
            exact Set.ncard_image_le
      _ = Fintype.card {j // j ∈ remaining_inequality_indices A b} := by
            simp
  -- Bound the finite set of facets by the finite family of remaining inequality rows.
  calc
    {F : Set (Fin n → ℝ) | IsFacetOf (primal_feasible_region A b) F}.ncard
        ≤ (Set.range rowFacet).ncard := by
          exact Set.ncard_le_ncard hsubset hrowFacet_finite
    _ ≤ Fintype.card {j // j ∈ remaining_inequality_indices A b} := hrange_le
    _ ≤ m := by
          simpa using
            (Fintype.card_subtype_le fun j : Fin m ↦ j ∈ remaining_inequality_indices A b)

/-- A nonempty exposed face of a feasible region is determined by the nonimplicit rows that
are tight at every point of the face. -/
lemma exposedFace_eq_activeConstraintFace_remainingRows
    {m k : ℕ}
    {P F : Set (Fin k → ℝ)}
    {A : Matrix (Fin m) (Fin k) ℝ}
    {b : Fin m → ℝ}
    (hP_eq : P = primal_feasible_region A b)
    (hF : IsExposed ℝ P F)
    (hF_nonempty : F.Nonempty) :
    F =
      active_constraint_face A b
        {i : Fin m |
          i ∈ remaining_inequality_indices A b ∧
            ∀ x ∈ F, (Matrix.mulVec A x) i = b i} := by
  classical
  subst hP_eq
  obtain ⟨I, hI⟩ := exists_eq_active_constraint_face_of_isExposed A b F hF hF_nonempty
  ext x
  constructor
  · intro hxF
    have hxI : x ∈ active_constraint_face A b I := by
      simpa [hI] using hxF
    have hxP : x ∈ primal_feasible_region A b :=
      mem_polyhedron_of_mem_active_constraint_face hxI
    -- Every point of the face satisfies the canonical remaining-row equalities and stays feasible
    -- on the inactive rows.
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      exact hi.2 x hxF
    · intro i hi
      exact ((mem_primal_feasible_region_iff A b x).1 hxP) i
  · intro hxActive
    have hxP : x ∈ primal_feasible_region A b :=
      mem_polyhedron_of_mem_active_constraint_face hxActive
    have hxI : x ∈ active_constraint_face A b I := by
      -- Rows outside the remaining subsystem are implicit equalities and hold throughout the
      -- feasible region.
      refine (mem_active_constraint_face_iff).2 ?_
      constructor
      · intro i hiI
        by_cases hi_remaining : i ∈ remaining_inequality_indices A b
        · have hi_active :
            i ∈
              {j : Fin m |
                j ∈ remaining_inequality_indices A b ∧
                  ∀ y ∈ F, (Matrix.mulVec A y) j = b j} := by
            refine ⟨hi_remaining, ?_⟩
            intro y hyF
            have hyI : y ∈ active_constraint_face A b I := by
              simpa [hI] using hyF
            exact (mem_active_constraint_face_iff.mp hyI).1 i hiI
          exact (mem_active_constraint_face_iff.mp hxActive).1 i hi_active
        · have hi_implicit : is_implicit_equality A b i := by
            by_contra hi_not_implicit
            exact hi_remaining ((mem_remaining_inequality_indices_iff A b i).2 hi_not_implicit)
          exact hi_implicit hxP
      · intro i hiI
        exact ((mem_primal_feasible_region_iff A b x).1 hxP) i
    simpa [hI] using hxI

/-- The number of nonempty exposed faces of a feasible region is at most two to the power
of the number of its nonimplicit rows. -/
lemma faceCount_le_two_pow_remainingRows
    {m k : ℕ}
    {P : Set (Fin k → ℝ)}
    {A : Matrix (Fin m) (Fin k) ℝ}
    {b : Fin m → ℝ}
    (hP_eq : P = primal_feasible_region A b) :
    faceCount P ≤ 2 ^ (remaining_inequality_indices A b).ncard := by
  classical
  subst hP_eq
  let rowsType := {i // i ∈ remaining_inequality_indices A b}
  let countedFaces : Set (Set (Fin k → ℝ)) :=
    {F | IsExposed ℝ (primal_feasible_region A b) F ∧ F.Nonempty}
  let faceRowsSet : Set (Fin k → ℝ) → Set rowsType :=
    fun F ↦ {i | ∀ x ∈ F, (Matrix.mulVec A x) i.1 = b i.1}
  let faceRows : Set (Fin k → ℝ) → Finset rowsType :=
    fun F ↦ (faceRowsSet F).toFinite.toFinset
  let faceRowsAmbient : Set (Fin k → ℝ) → Set (Fin m) :=
    fun F ↦
      {i : Fin m |
        i ∈ remaining_inequality_indices A b ∧
          ∀ x ∈ F, (Matrix.mulVec A x) i = b i}
  have hfaceRows_inj : Set.InjOn faceRows countedFaces := by
    intro F₁ hF₁ F₂ hF₂ hEq
    rcases hF₁ with ⟨hF₁_exposed, hF₁_nonempty⟩
    rcases hF₂ with ⟨hF₂_exposed, hF₂_nonempty⟩
    have hRowsSubtypeEq : faceRowsSet F₁ = faceRowsSet F₂ := by
      ext i
      have hi_mem :
          i ∈ faceRows F₁ ↔ i ∈ faceRows F₂ := by
        simpa [faceRows] using congrArg (fun s : Finset rowsType ↦ i ∈ s) hEq
      simpa [faceRows, faceRowsSet] using hi_mem
    have hRowsAmbientEq : faceRowsAmbient F₁ = faceRowsAmbient F₂ := by
      ext i
      constructor
      · intro hi
        refine ⟨hi.1, ?_⟩
        have hiSubtype : (⟨i, hi.1⟩ : rowsType) ∈ faceRowsSet F₁ := hi.2
        have hiSubtype' : (⟨i, hi.1⟩ : rowsType) ∈ faceRowsSet F₂ := by
          rw [← hRowsSubtypeEq]
          exact hiSubtype
        exact hiSubtype'
      · intro hi
        refine ⟨hi.1, ?_⟩
        have hiSubtype : (⟨i, hi.1⟩ : rowsType) ∈ faceRowsSet F₂ := hi.2
        have hiSubtype' : (⟨i, hi.1⟩ : rowsType) ∈ faceRowsSet F₁ := by
          rw [hRowsSubtypeEq]
          exact hiSubtype
        exact hiSubtype'
    have hF₁_eq :
        F₁ = active_constraint_face A b (faceRowsAmbient F₁) :=
      exposedFace_eq_activeConstraintFace_remainingRows rfl hF₁_exposed hF₁_nonempty
    have hF₂_eq :
        F₂ = active_constraint_face A b (faceRowsAmbient F₂) :=
      exposedFace_eq_activeConstraintFace_remainingRows rfl hF₂_exposed hF₂_nonempty
    calc
      F₁ = active_constraint_face A b (faceRowsAmbient F₁) := hF₁_eq
      _ = active_constraint_face A b (faceRowsAmbient F₂) := by rw [hRowsAmbientEq]
      _ = F₂ := hF₂_eq.symm
  -- Compare the finite counted face family with the full powerset of the remaining-row type.
  have huniv_card :
      (Set.univ : Set (Finset rowsType)).ncard =
        2 ^ (remaining_inequality_indices A b).ncard := by
    calc
      (Set.univ : Set (Finset rowsType)).ncard = Fintype.card (Finset rowsType) := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = 2 ^ Fintype.card rowsType := by
            rw [Fintype.card_finset]
      _ = 2 ^ (remaining_inequality_indices A b).ncard := by
            have hrows_card : Fintype.card rowsType = (remaining_inequality_indices A b).ncard := by
              simpa [rowsType] using
                (Set.fintypeCard_eq_ncard (s := remaining_inequality_indices A b))
            rw [hrows_card]
  calc
    faceCount (primal_feasible_region A b) = countedFaces.ncard := by rfl
    _ ≤ (Set.univ : Set (Finset rowsType)).ncard := by
          exact
            Set.ncard_le_ncard_of_injOn
              faceRows
              (by intro F hF; simp)
              hfaceRows_inj
              (Set.toFinite _)
    _ ≤ 2 ^ (remaining_inequality_indices A b).ncard := by
          rw [huniv_card]

/-- If a feasible region is nonempty and every nonimplicit row is irredundant, the number of
nonimplicit rows is at most the number of facets. -/
lemma remainingRows_ncard_le_facetCount
    {m k : ℕ}
    {P : Set (Fin k → ℝ)}
    {A : Matrix (Fin m) (Fin k) ℝ}
    {b : Fin m → ℝ}
    (hP_eq : P = primal_feasible_region A b)
    (hP_nonempty : P.Nonempty)
    (hminimal :
      ∀ i : Fin m, ¬ is_implicit_equality A b i → is_irredundant_row A b i) :
    (remaining_inequality_indices A b).ncard ≤
      {F : Set (Fin k → ℝ) | IsFacetOf P F}.ncard := by
  classical
  subst hP_eq
  have hfacets :
      {F : Set (Fin k → ℝ) | is_facet (primal_feasible_region A b) F} =
        {F : Set (Fin k → ℝ) | IsFacetOf (primal_feasible_region A b) F} := by
    ext F
    constructor
    · intro hF
      have hfacet : is_facet (primal_feasible_region A b) F := hF
      have hexposed := (is_proper_face_iff.mp (is_facet_to_is_proper_face hfacet)).1
      obtain ⟨hn, hdim⟩ :=
        (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
          A b hP_nonempty F hexposed).1 hfacet
      exact isFacetOf_iff.mpr ⟨hn, hexposed, hdim⟩
    · intro hF
      obtain ⟨hn, hexposed, hdim⟩ := isFacetOf_iff.mp hF
      exact (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
        A b hP_nonempty F hexposed).2 ⟨hn, hdim⟩
  have heq := ncard_facets_eq_card_nonimplicit_rows_of_minimal_representation A b
    hP_nonempty hminimal
  rw [hfacets, Set.fintypeCard_eq_ncard] at heq
  exact heq.symm.le

end MatrixPolyhedron
