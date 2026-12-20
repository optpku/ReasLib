/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
public import ReasLib.Optimization.Constraints.MinimalRepresentation
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetInterior
import ReasLib.Optimization.LinearProgramming.ImplicitEquality
public import ReasLib.Optimization.LinearProgramming.RowRestriction
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Facet presentations normalized at an interior point

A centered presentation writes each facet inequality as
`normal ⬝ᵥ (x - center) ≤ 1` and indexes each facet exactly once.
An irredundant description can be put in this form at an interior point.
For a full-dimensional polyhedron the normalized normals at a fixed center are
unique up to reindexing. Directions with strictly negative pairing against every
normal lie in the interior of the recession cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 6.2.2 and 6.3.2.
-/

public section

open scoped BigOperators Matrix

noncomputable section

variable {p q : ℕ}

/-- The normalized facet functional centered at `xbar` with normal `d`. -/
@[expose] def centered_facet_functional
    (xbar d x : Fin p → ℝ) : ℝ :=
  d ⬝ᵥ (x - xbar)

/-- `centered_facet_functional xbar d x` is the displayed sum
`∑ h, d_h * (x_h - xbar_h)`. -/
theorem centered_facet_functional_def
    (xbar d x : Fin p → ℝ) :
    centered_facet_functional xbar d x =
      ∑ h : Fin p, d h * (x h - xbar h) := by
  simp [centered_facet_functional, dotProduct]

/-- The polyhedron cut out by the normalized centered inequalities with normals `normals`. -/
@[expose] def centered_polyhedron_of_normals
    {t : ℕ}
    (xbar : Fin p → ℝ)
    (normals : Fin t → Fin p → ℝ) : Set (Fin p → ℝ) :=
  {x | ∀ i : Fin t, centered_facet_functional xbar (normals i) x ≤ 1}

/-- Membership in `centered_polyhedron_of_normals xbar normals` means satisfying each normalized
facet inequality. -/
theorem mem_centered_polyhedron_of_normals_iff
    {t : ℕ}
    (xbar : Fin p → ℝ)
    (normals : Fin t → Fin p → ℝ)
    (x : Fin p → ℝ) :
    x ∈ centered_polyhedron_of_normals xbar normals ↔
      ∀ i : Fin t, centered_facet_functional xbar (normals i) x ≤ 1 :=
  Iff.rfl

/-- The centered inequalities `centered_facet_functional xbar (normals i) x ≤ 1` are exactly the
ordinary matrix inequalities `normals *ᵥ x ≤ fun i ↦ 1 + normals i ⬝ᵥ xbar`. -/
theorem centered_polyhedron_of_normals_eq_polyhedron_le_set
    {t : ℕ}
    (xbar : Fin p → ℝ)
    (normals : Fin t → Fin p → ℝ) :
    centered_polyhedron_of_normals xbar normals =
      primal_feasible_region normals (fun i : Fin t ↦ 1 + normals i ⬝ᵥ xbar) := by
  ext x
  constructor
  · intro hx i
    have hi := hx i
    rw [centered_facet_functional, dotProduct_sub] at hi
    simpa [Matrix.mulVec] using hi
  · intro hx i
    have hi :
        normals i ⬝ᵥ x ≤ 1 + normals i ⬝ᵥ xbar := by
      simpa [Matrix.mulVec] using hx i
    rw [centered_facet_functional, dotProduct_sub]
    linarith

/-- The equality slice of `K` where the centered functional with normal `d` equals one. -/
@[expose] def centered_facet_face
    (xbar : Fin p → ℝ)
    (K : Set (Fin p → ℝ))
    (d : Fin p → ℝ) : Set (Fin p → ℝ) :=
  face_set K d (1 + d ⬝ᵥ xbar)

/-- `centered_facet_face xbar K d` is the canonical equality face `face_set K d (1 + d ⬝ᵥ xbar)`
coming from the centered inequality `d ⬝ᵥ (x - xbar) ≤ 1`. -/
theorem centered_facet_face_eq_face_set
    (xbar : Fin p → ℝ)
    (K : Set (Fin p → ℝ))
    (d : Fin p → ℝ) :
    centered_facet_face xbar K d = face_set K d (1 + d ⬝ᵥ xbar) :=
  rfl

/-- Membership in `centered_facet_face xbar K d` means belonging to `K` and saturating the
corresponding normalized facet inequality. -/
theorem mem_centered_facet_face_iff
    (xbar : Fin p → ℝ)
    (K : Set (Fin p → ℝ))
    (d x : Fin p → ℝ) :
    x ∈ centered_facet_face xbar K d ↔
      x ∈ K ∧ centered_facet_functional xbar d x = 1 := by
  rw [centered_facet_face_eq_face_set, mem_face_set_iff]
  constructor
  · rintro ⟨hxK, hxface⟩
    refine ⟨hxK, ?_⟩
    rw [centered_facet_functional, dotProduct_sub]
    linarith
  · rintro ⟨hxK, hxface⟩
    refine ⟨hxK, ?_⟩
    rw [centered_facet_functional, dotProduct_sub] at hxface
    linarith

/-- A centered facet presentation of `K` at `xbar` is a normalized finite family of facet
inequalities whose associated equality sets are exactly the facets of `K`. -/
@[expose] def IsCenteredFacetPresentation
    {t : ℕ}
    (K : Set (Fin p → ℝ))
    (xbar : Fin p → ℝ)
    (normals : Fin t → Fin p → ℝ) : Prop :=
  K = centered_polyhedron_of_normals xbar normals ∧
    (∀ i : Fin t, IsFacetOf K (centered_facet_face xbar K (normals i))) ∧
    ∀ F : Set (Fin p → ℝ), IsFacetOf K F →
      ∃! i : Fin t, F = centered_facet_face xbar K (normals i)

/-- `IsCenteredFacetPresentation K xbar normals` unfolds to a normalized facet presentation whose
equality faces are exactly the facets of `K`. -/
theorem isCenteredFacetPresentation_iff
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ} :
    IsCenteredFacetPresentation K xbar normals ↔
      K = centered_polyhedron_of_normals xbar normals ∧
        (∀ i : Fin t, IsFacetOf K (centered_facet_face xbar K (normals i))) ∧
        ∀ F : Set (Fin p → ℝ), IsFacetOf K F →
          ∃! i : Fin t, F = centered_facet_face xbar K (normals i) :=
  Iff.rfl

namespace IsCenteredFacetPresentation

/-- A centered facet presentation identifies `K` with the normalized centered inequality system
cut out by its indexed facet normals. -/
theorem eq_centered_polyhedron_of_normals
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (h : IsCenteredFacetPresentation K xbar normals) :
    K = centered_polyhedron_of_normals xbar normals :=
  h.1

/-- Every indexed equality face in a centered facet presentation is a facet of `K`. -/
theorem isFacetOf
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (h : IsCenteredFacetPresentation K xbar normals)
    (i : Fin t) :
    IsFacetOf K (centered_facet_face xbar K (normals i)) :=
  h.2.1 i

/-- Every facet of `K` appears exactly once among the indexed centered equality faces. -/
theorem existsUnique_index
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (h : IsCenteredFacetPresentation K xbar normals)
    (F : Set (Fin p → ℝ))
    (hF : IsFacetOf K F) :
    ∃! i : Fin t, F = centered_facet_face xbar K (normals i) :=
  h.2.2 F hF

/-- The index count of a centered facet presentation equals the cardinality of the facet set. -/
theorem indexCard_eq_facetsNcard
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (hpresentation : IsCenteredFacetPresentation K xbar normals) :
    t = {F : Set (Fin p → ℝ) | IsFacetOf K F}.ncard := by
  -- Enumerate the facet set by the indexed equality faces of the presentation.
  symm
  refine Set.ncard_eq_of_bijective
    (fun i hi ↦ centered_facet_face xbar K (normals ⟨i, hi⟩)) ?_ ?_ ?_
  · intro F hF
    obtain ⟨i, hi, _hiUnique⟩ := hpresentation.existsUnique_index F hF
    exact ⟨i, i.isLt, hi.symm⟩
  · intro i hi
    exact hpresentation.isFacetOf ⟨i, hi⟩
  · intro i j hi hj hij
    exact congrArg Fin.val
      ((hpresentation.existsUnique_index
        (centered_facet_face xbar K (normals ⟨i, hi⟩))
        (hpresentation.isFacetOf ⟨i, hi⟩)).unique rfl hij)

end IsCenteredFacetPresentation

/-- A centered facet presentation of a full-dimensional set is a minimal representation
with no equality rows. -/
lemma minimalRepresentationOfCenteredFacetPresentation
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (hfull : affineSpan ℝ K = ⊤)
    (hpresentation : IsCenteredFacetPresentation K xbar normals) :
    is_minimal_representation
      K
      (0 : Matrix (Fin 0) (Fin p) ℝ)
      (0 : Fin 0 → ℝ)
      normals
      (fun i : Fin t ↦ 1 + normals i ⬝ᵥ xbar) := by
  let rhs : Fin t → ℝ := fun i : Fin t ↦ 1 + normals i ⬝ᵥ xbar
  have hK_eq_polyhedron : K = primal_feasible_region normals rhs := by
    calc
      K = centered_polyhedron_of_normals xbar normals :=
        hpresentation.eq_centered_polyhedron_of_normals
      _ = primal_feasible_region normals rhs :=
        centered_polyhedron_of_normals_eq_polyhedron_le_set xbar normals
  have hfull_polyhedron : affineSpan ℝ (primal_feasible_region normals rhs) = ⊤ := by
    simpa [hK_eq_polyhedron] using hfull
  have hpolyhedron_nonempty : (primal_feasible_region normals rhs).Nonempty := by
    rcases
        (Convex.interior_nonempty_iff_affineSpan_eq_top (convex_primal_feasible_region normals rhs)).2
          hfull_polyhedron with
      ⟨z, hz⟩
    exact ⟨z, interior_subset hz⟩
  refine
    { eq_polyhedron := ?_
      eq_affine_hull := ?_
      full_row_rank := ?_
      row_is_facet := ?_
      facets_exhausted := ?_ }
  · -- Rewrite the mixed system with no equality rows back to the centered inequalities.
    calc
      K = primal_feasible_region normals rhs := hK_eq_polyhedron
      _ =
          mixed_constraint_polyhedron
            normals
            rhs
            (0 : Matrix (Fin 0) (Fin p) ℝ)
            (0 : Fin 0 → ℝ) := by
            ext x
            change x ∈ primal_feasible_region normals rhs ↔
              normals *ᵥ x ≤ rhs ∧ (0 : Matrix (Fin 0) (Fin p) ℝ) *ᵥ x = 0
            constructor
            · intro hx
              refine ⟨hx, ?_⟩
              ext i
              exact Fin.elim0 i
            · rintro ⟨hx, _hxeq⟩
              exact hx
  · -- Full dimensionality identifies the affine hull with the empty equality system `Set.univ`.
    ext x
    simp [hfull]
  · -- The empty equality subsystem has rank zero definitionally.
    simp
  · -- Each centered equality face is declared to be a facet in the presentation data.
    intro i
    rcases isFacetOf_iff.mp (hpresentation.isFacetOf i) with
      ⟨hface_nonempty, hface_exposed, hface_codim⟩
    have hface_exposed_polyhedron :
        IsExposed
          ℝ
          (primal_feasible_region normals rhs)
          (face_set (primal_feasible_region normals rhs) (normals i) (rhs i)) := by
      simpa [hK_eq_polyhedron, rhs, centered_facet_face_eq_face_set] using hface_exposed
    have hface_nonempty_polyhedron :
        (face_set (primal_feasible_region normals rhs) (normals i) (rhs i)).Nonempty := by
      simpa [hK_eq_polyhedron, rhs, centered_facet_face_eq_face_set] using hface_nonempty
    have hface_codim_polyhedron :
        Module.finrank ℝ
            (affineSpan ℝ
              (face_set (primal_feasible_region normals rhs) (normals i) (rhs i))).direction +
          1 =
          Module.finrank ℝ (affineSpan ℝ (primal_feasible_region normals rhs)).direction := by
      cases hK_eq_polyhedron
      rw [centered_facet_face_eq_face_set] at hface_codim
      exact hface_codim
    rw [hK_eq_polyhedron]
    exact
      isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
        normals
        rhs
        (face_set (primal_feasible_region normals rhs) (normals i) (rhs i))
        hface_exposed_polyhedron
        hface_nonempty_polyhedron
        hface_codim_polyhedron
  · -- Every facet appears exactly once among the centered equality faces by hypothesis.
    intro F hF
    have hF_exposed : IsExposed ℝ K F :=
      (is_proper_face_iff.mp (is_facet_to_is_proper_face hF)).1
    have hF_polyhedron : is_facet (primal_feasible_region normals rhs) F := by
      simpa [hK_eq_polyhedron] using hF
    have hF_exposed_polyhedron : IsExposed ℝ (primal_feasible_region normals rhs) F := by
      simpa [hK_eq_polyhedron] using hF_exposed
    have hF_nonempty_polyhedron :
        F.Nonempty := by
      exact
        (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
          normals
          rhs
          hpolyhedron_nonempty
          F
          hF_exposed_polyhedron).mp hF_polyhedron |>.1
    have hF_codim_polyhedron :
        Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (primal_feasible_region normals rhs)).direction := by
      exact
        (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
          normals
          rhs
          hpolyhedron_nonempty
          F
          hF_exposed_polyhedron).mp hF_polyhedron |>.2
    have hF_isFacetOf : IsFacetOf K F := by
      refine isFacetOf_iff.mpr ?_
      refine ⟨?_, ?_, ?_⟩
      · exact hF_nonempty_polyhedron
      · simpa [hK_eq_polyhedron] using hF_exposed_polyhedron
      · cases hK_eq_polyhedron
        simpa using hF_codim_polyhedron
    simpa [centered_facet_face_eq_face_set] using hpresentation.existsUnique_index F hF_isFacetOf

/-- In a full-dimensional centered facet presentation, an intrinsic-interior point of one facet
strictly satisfies every other normalized facet inequality. -/
lemma centeredFacetIntrinsicInterior_strict
    {B : Set (Fin q → ℝ)} {f : (Fin q → ℝ)} {t : ℕ} {normals : Fin t → (Fin q → ℝ)}
    (hfull : affineSpan ℝ B = ⊤)
    (hpresentation : IsCenteredFacetPresentation B f normals)
    (i j : Fin t) (hji : j ≠ i) {x : (Fin q → ℝ)}
    (hx : x ∈ intrinsicInterior ℝ (centered_facet_face f B (normals i))) :
    centered_facet_functional f (normals j) x < 1 := by
  let rhs : Fin t → ℝ := fun k ↦ 1 + normals k ⬝ᵥ f
  have hBpoly : B = primal_feasible_region normals rhs := by
    calc
      B = centered_polyhedron_of_normals f normals :=
        hpresentation.eq_centered_polyhedron_of_normals
      _ = primal_feasible_region normals rhs :=
        centered_polyhedron_of_normals_eq_polyhedron_le_set f normals
  have hminimal :=
    minimalRepresentationOfCenteredFacetPresentation hfull hpresentation
  have hactiveFace (k : Fin t) :
      active_constraint_face normals rhs ({k} : Set (Fin t)) =
        face_set B (normals k) (rhs k) := by
    -- The centered presentation and the active-row presentation describe the same facet.
    calc
      active_constraint_face normals rhs ({k} : Set (Fin t)) =
          face_set (primal_feasible_region normals rhs) (normals k) (rhs k) :=
        active_constraint_face_singleton_eq normals rhs k
      _ = face_set B (normals k) (rhs k) := by rw [hBpoly]
  have hfacet (k : Fin t) :
      is_facet (primal_feasible_region normals rhs)
        (active_constraint_face normals rhs ({k} : Set (Fin t))) := by
    rw [active_constraint_face_singleton_eq normals rhs k]
    have hk := hminimal.row_is_facet k
    rw [hBpoly] at hk
    simpa [rhs] using hk
  have hjRemaining : j ∈ remaining_inequality_indices normals rhs := by
    -- Every row of a minimal facet representation is non-implicit.
    exact remaining_row_of_eq_singletonFacet_of_isFacet normals rhs j j (hfacet j) rfl
  have hfacesNe :
      active_constraint_face normals rhs ({j} : Set (Fin t)) ≠
        active_constraint_face normals rhs ({i} : Set (Fin t)) := by
    intro hfaces
    apply hji
    apply is_minimal_representation.facet_injective hminimal
    calc
      face_set B (normals j) (rhs j) =
          active_constraint_face normals rhs ({j} : Set (Fin t)) := (hactiveFace j).symm
      _ = active_constraint_face normals rhs ({i} : Set (Fin t)) := hfaces
      _ = face_set B (normals i) (rhs i) := hactiveFace i
  have hxActive :
      x ∈ intrinsicInterior ℝ
        (active_constraint_face normals rhs ({i} : Set (Fin t))) := by
    have hcenteredFace :
        centered_facet_face f B (normals i) =
          active_constraint_face normals rhs ({i} : Set (Fin t)) := by
      calc
        centered_facet_face f B (normals i) =
            face_set B (normals i) (rhs i) := by rfl
        _ = active_constraint_face normals rhs ({i} : Set (Fin t)) := (hactiveFace i).symm
    rwa [hcenteredFace] at hx
  have hrow : Matrix.mulVec normals x j < rhs j :=
    intrinsicInteriorPoint_strictOnDistinctMinimalRow
      hjRemaining (hfacet i) hfacesNe hxActive
  -- Return from the uncentered row presentation to the normalized centered functional.
  simp only [rhs, Matrix.mulVec, centered_facet_functional, dotProduct_sub] at hrow ⊢
  linarith

/-- Two centered facet presentations of a full-dimensional set at the same center
have exactly the same normals up to reindexing. -/
lemma IsCenteredFacetPresentation.exists_equiv_eq
    {t t' : ℕ}
    [_ht : NeZero t]
    [_ht' : NeZero t']
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    {normals' : Fin t' → Fin p → ℝ}
    (hfull : affineSpan ℝ K = ⊤)
    (hpresentation : IsCenteredFacetPresentation K xbar normals)
    (hpresentation' : IsCenteredFacetPresentation K xbar normals') :
    ∃ e : Fin t ≃ Fin t', ∀ i : Fin t, normals' (e i) = normals i := by
  let hmin :=
    minimalRepresentationOfCenteredFacetPresentation hfull hpresentation
  let hmin' :=
    minimalRepresentationOfCenteredFacetPresentation hfull hpresentation'
  obtain ⟨e, he⟩ :=
    is_minimal_representation.exists_equiv_row_eq_pos_smul
      K
      normals
      (fun i : Fin t ↦ 1 + normals i ⬝ᵥ xbar)
      normals'
      (fun i : Fin t' ↦ 1 + normals' i ⬝ᵥ xbar)
      hmin
      hmin'
  refine ⟨e, ?_⟩
  intro i
  obtain ⟨lam, hlam_pos, hlam_pair⟩ := he i
  -- Compare the scalar component against the dot-product normalization at `xbar`.
  have hlam_eq_one : lam = 1 := by
    have hfst : normals' (e i) = lam • normals i := congrArg Prod.fst hlam_pair
    have hsnd :
        1 + normals' (e i) ⬝ᵥ xbar = lam * (1 + normals i ⬝ᵥ xbar) :=
      congrArg Prod.snd hlam_pair
    have hdot : (lam • normals i) ⬝ᵥ xbar = lam * (normals i ⬝ᵥ xbar) := by
      simp [dotProduct, Finset.mul_sum]
      ring
    have hlam_left : 1 = lam := by
      calc
        1 = (1 + normals' (e i) ⬝ᵥ xbar) - normals' (e i) ⬝ᵥ xbar := by ring
        _ = lam * (1 + normals i ⬝ᵥ xbar) - (lam • normals i) ⬝ᵥ xbar := by
              rw [hsnd, hfst]
        _ = lam := by
              rw [hdot]
              ring
    linarith
  -- With the scaling fixed to `1`, the vector component is the desired equality.
  simpa [hlam_eq_one] using congrArg Prod.fst hlam_pair

/-- Moving from `xbar` along a ray turns the centered facet functional
into the scalar slope `t * (d ⬝ᵥ r)`. -/
lemma centered_facet_functional_add_smul
    (xbar d r : Fin p → ℝ)
    (t : ℝ) :
    centered_facet_functional xbar d (xbar + t • r) = t * (d ⬝ᵥ r) := by
  -- The centered difference cancels the base point, so only the ray contribution remains.
  rw [centered_facet_functional]
  have hsub : xbar + t • r - xbar = t • r := by
    ext i
    simp
  rw [hsub]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]

/-- The center of a centered facet presentation belongs to the presented
polyhedron. -/
lemma IsCenteredFacetPresentation.center_mem
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (hpresentation : IsCenteredFacetPresentation K xbar normals) :
    xbar ∈ K := by
  -- At the center every normalized facet functional is `0`, so all inequalities are satisfied.
  have hxbar_mem :
      xbar ∈ centered_polyhedron_of_normals xbar normals := by
    intro i
    simp [centered_facet_functional]
  simpa [hpresentation.eq_centered_polyhedron_of_normals] using hxbar_mem

/-- Strict satisfaction of every row in a finite linear-inequality
system puts the point in the ambient interior of the feasible set. -/
private lemma MatrixPolyhedron.strictRows_memInterior_polyhedronLeSet
    {ι : Type*}
    [Finite ι]
    {A : Matrix ι (Fin p) ℝ}
    {b : ι → ℝ}
    {x : Fin p → ℝ}
    (hstrict : ∀ i : ι, (A *ᵥ x) i < b i) :
    x ∈ interior {y : Fin p → ℝ | A *ᵥ y ≤ b} := by
  let U : Set (Fin p → ℝ) := {y : Fin p → ℝ | ∀ i : ι, (A *ᵥ y) i < b i}
  have hU_open : IsOpen U := by
    -- Rewrite the strict row system as a finite intersection of open halfspaces.
    classical
    rw [show U = ⋂ i : ι, {y : Fin p → ℝ | (A *ᵥ y) i < b i} by
      ext y
      simp [U]]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous fun y : Fin p → ℝ ↦ (A *ᵥ y) i := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact isOpen_lt hcont continuous_const
  have hxU : x ∈ U := hstrict
  have hUSubset : U ⊆ {y : Fin p → ℝ | A *ᵥ y ≤ b} := by
    intro y hy i
    exact (hy i).le
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hUSubset

/-- The center of a centered facet presentation is an interior point of
the presented polyhedron. -/
lemma IsCenteredFacetPresentation.center_mem_interior
    {t : ℕ}
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {normals : Fin t → Fin p → ℝ}
    (hpresentation : IsCenteredFacetPresentation K xbar normals) :
    xbar ∈ interior K := by
  let rhs : Fin t → ℝ := fun i : Fin t ↦ 1 + normals i ⬝ᵥ xbar
  have hstrict : ∀ i : Fin t, (normals *ᵥ xbar) i < rhs i := by
    intro i
    dsimp [rhs]
    simp [Matrix.mulVec]
  have hxbar_mem :
      xbar ∈ interior (primal_feasible_region normals rhs) :=
    MatrixPolyhedron.strictRows_memInterior_polyhedronLeSet hstrict
  -- Reinterpret the strict rowwise interior witness in the centered coordinates of `K`.
  have hxbar_centered :
      xbar ∈ interior (centered_polyhedron_of_normals xbar normals) := by
    simpa [rhs, centered_polyhedron_of_normals_eq_polyhedron_le_set xbar normals] using hxbar_mem
  simpa [hpresentation.eq_centered_polyhedron_of_normals] using hxbar_centered

/-- If one row is tight at an interior point of a polyhedron, then that
row and right-hand side must both be zero. -/
private lemma MatrixPolyhedron.rowEq_zero_of_memInterior
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xbar : Fin p → ℝ}
    {i : Fin m}
    (hxbar : xbar ∈ interior (primal_feasible_region A b))
    (hxbar_eq : A i ⬝ᵥ xbar = b i) :
    (A i, b i) = 0 := by
  have hAi_zero : A i = 0 := by
    ext k
    let e : Fin p → ℝ := fun l ↦ if l = k then 1 else 0
    let line : ℝ → Fin p → ℝ := fun t ↦ xbar + t • e
    have hline_cont : Continuous line := by
      -- The parameterized line is the sum of a constant map and a scalar multiple of a constant
      -- direction.
      exact
        (continuous_const.add (continuous_id.smul continuous_const) :
          Continuous fun t : ℝ ↦ xbar + t • e)
    have hline_zero : line 0 ∈ interior (primal_feasible_region A b) := by
      simpa [line, e] using hxbar
    have hline_preimage :
        {t : ℝ | line t ∈ interior (primal_feasible_region A b)} ∈ nhds (0 : ℝ) := by
      exact
        hline_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hline_zero)
    rcases Metric.mem_nhds_iff.mp hline_preimage with ⟨ε, hεpos, hεball⟩
    let δ : ℝ := ε / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact half_pos hεpos
    let xplus : Fin p → ℝ := xbar + δ • e
    let xminus : Fin p → ℝ := xbar - δ • e
    have hxplus_mem : xplus ∈ primal_feasible_region A b := by
      -- The open interior contains a symmetric interval of line parameters around `0`.
      have hδball : δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        simpa [sub_zero, abs_of_nonneg hδpos.le, δ] using half_lt_self hεpos
      exact interior_subset (by simpa [line, xplus] using hεball hδball)
    have hxminus_mem : xminus ∈ primal_feasible_region A b := by
      -- The backward parameter `-δ` lies in the same one-dimensional neighborhood.
      have hnegδball : -δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        simpa [sub_zero, abs_of_neg, abs_of_nonneg hδpos.le, δ] using half_lt_self hεpos
      exact interior_subset (by simpa [line, xminus, sub_eq_add_neg] using hεball hnegδball)
    have hxplus_eq' : A i ⬝ᵥ xplus ≤ b i := hxplus_mem i
    have hxminus_eq' : A i ⬝ᵥ xminus ≤ b i := hxminus_mem i
    have hdot_e : A i ⬝ᵥ e = A i k := by
      simp [e, dotProduct]
    have hxplus_expand :
        A i ⬝ᵥ xplus = A i ⬝ᵥ xbar + A i k * δ := by
      -- The forward perturbation changes only the `k`th coordinate.
      calc
        A i ⬝ᵥ xplus = A i ⬝ᵥ (xbar + δ • e) := by
          rfl
        _ = A i ⬝ᵥ xbar + A i ⬝ᵥ (δ • e) := by
          rw [dotProduct_add]
        _ = A i ⬝ᵥ xbar + δ * (A i ⬝ᵥ e) := by
          rw [dotProduct_smul]
          simp [smul_eq_mul]
        _ = A i ⬝ᵥ xbar + A i k * δ := by
          rw [hdot_e]
          ring
    have hxminus_expand :
        A i ⬝ᵥ xminus = A i ⬝ᵥ xbar - A i k * δ := by
      -- The backward perturbation contributes the same coordinate with opposite sign.
      calc
        A i ⬝ᵥ xminus = A i ⬝ᵥ (xbar - δ • e) := by
          rfl
        _ = A i ⬝ᵥ xbar - A i ⬝ᵥ (δ • e) := by
          rw [dotProduct_sub]
        _ = A i ⬝ᵥ xbar - δ * (A i ⬝ᵥ e) := by
          rw [dotProduct_smul]
          simp [smul_eq_mul]
        _ = A i ⬝ᵥ xbar - A i k * δ := by
          rw [hdot_e]
          ring
    have hplus :
        A i ⬝ᵥ xbar + A i k * δ ≤ b i := by
      rw [← hxplus_expand]
      exact hxplus_eq'
    have hminus :
        A i ⬝ᵥ xbar - A i k * δ ≤ b i := by
      rw [← hxminus_expand]
      exact hxminus_eq'
    have hcoord_zero : A i k * δ = 0 := by
      linarith [hplus, hminus, hxbar_eq]
    exact (mul_eq_zero.mp hcoord_zero).resolve_right (ne_of_gt hδpos)
  have hbi_zero : b i = 0 := by
    symm
    simpa [hAi_zero, dotProduct] using hxbar_eq
  ext <;> simp [hAi_zero, hbi_zero]

/-- An implicit row of a polyhedron with an interior point must be the
trivial zero row, since the equality holds on a whole neighborhood. -/
private lemma MatrixPolyhedron.implicitEqualityRow_eq_zero_of_memInterior
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xbar : Fin p → ℝ}
    {i : Fin m}
    (hxbar : xbar ∈ interior (primal_feasible_region A b))
    (hi : is_implicit_equality A b i) :
    (A i, b i) = 0 := by
  -- Specialize the row-tightness lemma to the implicit equality evaluated at the interior point.
  exact MatrixPolyhedron.rowEq_zero_of_memInterior hxbar (hi (interior_subset hxbar))

/-- Every remaining row of a polyhedral presentation is strict at an
interior point, so its centered normalization denominator is positive. -/
private lemma MatrixPolyhedron.remainingRowSlack_pos_of_memInterior
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xbar : Fin p → ℝ}
    {j : Fin m}
    (hxbar : xbar ∈ interior (primal_feasible_region A b))
    (hj : j ∈ remaining_inequality_indices A b) :
    0 < b j - A j ⬝ᵥ xbar := by
  have hxbar_mem : xbar ∈ primal_feasible_region A b := interior_subset hxbar
  have hxbar_le : A j ⬝ᵥ xbar ≤ b j := hxbar_mem j
  have hj_not_implicit : ¬ is_implicit_equality A b j :=
    (mem_remaining_inequality_indices_iff A b j).1 hj
  by_contra hgap_not_pos
  have hgap_nonpos : b j - A j ⬝ᵥ xbar ≤ 0 := le_of_not_gt hgap_not_pos
  have hxbar_eq : A j ⬝ᵥ xbar = b j := by
    linarith
  have hrow_zero : (A j, b j) = 0 := MatrixPolyhedron.rowEq_zero_of_memInterior hxbar hxbar_eq
  have himplicit : is_implicit_equality A b j := by
    -- A zero row with zero right-hand side is tight on every feasible point.
    intro y hy
    have hAj_zero : A j = 0 := congrArg Prod.fst hrow_zero
    have hbj_zero : b j = 0 := congrArg Prod.snd hrow_zero
    simp [Matrix.mulVec, hAj_zero, hbj_zero, dotProduct]
  exact hj_not_implicit himplicit

/-- Normalizing a remaining irredundant row at an interior point turns
its active singleton face into the centered facet face cut out by the normalized normal. -/
private lemma MatrixPolyhedron.centeredFacetFace_eq_activeConstraintFace
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xbar : Fin p → ℝ}
    (hxbar : xbar ∈ interior (primal_feasible_region A b))
    (j : {i // i ∈ remaining_inequality_indices A b}) :
    centered_facet_face xbar (primal_feasible_region A b)
      ((remaining_inequality_rhs A b j - remaining_inequality_matrix A b j ⬝ᵥ xbar)⁻¹ •
        remaining_inequality_matrix A b j) =
      active_constraint_face A b ({j.1} : Set (Fin m)) := by
  have hgap_pos :
      0 <
        remaining_inequality_rhs A b j -
          remaining_inequality_matrix A b j ⬝ᵥ xbar := by
    -- The normalization denominator is exactly the positive slack of the remaining row at `xbar`.
    exact MatrixPolyhedron.remainingRowSlack_pos_of_memInterior (A := A) (b := b) (xbar := xbar) (j := j.1) hxbar j.2
  have hgap_ne :
      remaining_inequality_rhs A b j -
          remaining_inequality_matrix A b j ⬝ᵥ xbar ≠ 0 :=
    ne_of_gt hgap_pos
  have hrowdef : remaining_inequality_matrix A b j = A j.1 := by
    ext k
    simp
  have hrhsdef : remaining_inequality_rhs A b j = b j.1 := by
    simp
  let c : ℝ := (b j.1 - A j.1 ⬝ᵥ xbar)⁻¹
  have hc_pos : 0 < c := by
    exact inv_pos.mpr (by simpa [hrowdef, hrhsdef] using hgap_pos)
  have hc_gap : c * (b j.1 - A j.1 ⬝ᵥ xbar) = 1 := by
    exact inv_mul_cancel₀ (by exact hgap_ne)
  ext x
  rw [mem_centered_facet_face_iff, mem_active_constraint_face_iff]
  constructor
  · rintro ⟨hxK, hxeq⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi_eq : i = j.1 := by simpa using hi
      subst hi_eq
      have hscaled_eq : c * (A j.1 ⬝ᵥ x) - c * (A j.1 ⬝ᵥ xbar) = 1 := by
        simpa [c, centered_facet_functional, dotProduct_sub, smul_eq_mul, hrowdef] using hxeq
      have hrow_eq :
          A j.1 ⬝ᵥ x = b j.1 := by
        have hmul : c * (A j.1 ⬝ᵥ x) = c * b j.1 := by
          linarith [hscaled_eq, hc_gap]
        field_simp [c, ne_of_gt hc_pos] at hmul
        exact hmul
      simpa [Matrix.mulVec] using hrow_eq
    · intro i _hi
      exact hxK i
  · rintro ⟨hxEq, hxLe⟩
    have hxK : x ∈ primal_feasible_region A b := by
      intro i
      by_cases hi : i = j.1
      · subst hi
        exact le_of_eq (hxEq j.1 (by simp))
      · exact hxLe i (by simp [hi])
    refine ⟨hxK, ?_⟩
    have hrow_eq : A j.1 ⬝ᵥ x = b j.1 := hxEq j.1 (by simp)
    have hscaled_eq : c * (A j.1 ⬝ᵥ x) - c * (A j.1 ⬝ᵥ xbar) = 1 := by
      calc
        c * (A j.1 ⬝ᵥ x) - c * (A j.1 ⬝ᵥ xbar)
            = c * b j.1 - c * (A j.1 ⬝ᵥ xbar) := by rw [hrow_eq]
        _ = 1 := by linarith [hc_gap]
    simpa [c, centered_facet_functional, dotProduct_sub, smul_eq_mul, hrowdef] using hscaled_eq

/-- An irredundant inequality presentation can be normalized at an
interior point into a centered facet presentation. -/
lemma MatrixPolyhedron.exists_centeredFacetPresentation_of_irredundant
    {m : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xbar : Fin p → ℝ}
    (hxbar : xbar ∈ interior (primal_feasible_region A b))
    (hminimal : ∀ i : Fin m, ¬ is_implicit_equality A b i → is_irredundant_row A b i) :
    ∃ t : ℕ, ∃ normals : Fin t → Fin p → ℝ,
      IsCenteredFacetPresentation (primal_feasible_region A b) xbar normals := by
  let ι := {i // i ∈ remaining_inequality_indices A b}
  classical
  let rowFintype : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (@Fintype.card ι rowFintype) := @Fintype.equivFin ι rowFintype
  let normals : Fin (@Fintype.card ι rowFintype) → Fin p → ℝ := fun i ↦
    ((remaining_inequality_rhs A b (e.symm i) -
          remaining_inequality_matrix A b (e.symm i) ⬝ᵥ xbar)⁻¹ •
      remaining_inequality_matrix A b (e.symm i))
  have hnonempty : (primal_feasible_region A b).Nonempty := ⟨xbar, interior_subset hxbar⟩
  have hfacets :
      {F : Set (Fin p → ℝ) | is_facet (primal_feasible_region A b) F} =
        Set.range (fun i : ι ↦ active_constraint_face A b ({i.1} : Set (Fin m))) :=
    facets_eq_range_singleton_face_of_minimal_rep
      A
      b
      hnonempty
      hminimal
  refine ⟨@Fintype.card ι rowFintype, normals, ?_⟩
  constructor
  · -- Compare feasibility row-by-row after dividing each remaining row by its positive slack.
    ext x
    constructor
    · intro hx i
      let j : ι := e.symm i
      have hrow : A j.1 ⬝ᵥ x ≤ b j.1 := hx j.1
      have hgap_pos : 0 < b j.1 - A j.1 ⬝ᵥ xbar := by
        exact MatrixPolyhedron.remainingRowSlack_pos_of_memInterior (A := A) (b := b) (xbar := xbar) (j := j.1)
          hxbar j.2
      have hrowdef : remaining_inequality_matrix A b j = A j.1 := by
        ext k
        simp
      let c : ℝ := (b j.1 - A j.1 ⬝ᵥ xbar)⁻¹
      have hc_pos : 0 < c := by
        dsimp [c]
        positivity
      have hc_gap : c * (b j.1 - A j.1 ⬝ᵥ xbar) = 1 := by
        simpa [c] using inv_mul_cancel₀ (ne_of_gt hgap_pos)
      have hscaled :
          c * (A j.1 ⬝ᵥ x) - c * (A j.1 ⬝ᵥ xbar) ≤ 1 := by
        calc
          c * (A j.1 ⬝ᵥ x) - c * (A j.1 ⬝ᵥ xbar)
              ≤ c * b j.1 - c * (A j.1 ⬝ᵥ xbar) := by
                  nlinarith [hrow, hc_pos]
          _ = 1 := by linarith [hc_gap]
      have hcentered : centered_facet_functional xbar (normals i) x ≤ 1 := by
        have hn : normals i = c • A j.1 := by
          change (remaining_inequality_rhs A b j - remaining_inequality_matrix A b j ⬝ᵥ xbar)⁻¹ • remaining_inequality_matrix A b j = _
          rw [hrowdef]
          rfl
        simpa [hn, centered_facet_functional, dotProduct_sub, smul_eq_mul] using hscaled
      exact hcentered
    · intro hx i
      by_cases hi : is_implicit_equality A b i
      · -- Implicit rows vanish at an interior point, so they impose no further inequality.
        have hzero : (A i, b i) = 0 :=
          MatrixPolyhedron.implicitEqualityRow_eq_zero_of_memInterior (A := A) (b := b) (xbar := xbar) hxbar hi
        have hAi_zero : A i = 0 := congrArg Prod.fst hzero
        have hbi_zero : b i = 0 := congrArg Prod.snd hzero
        simp [Matrix.mulVec, hAi_zero, hbi_zero, dotProduct]
      · have hi_remaining : i ∈ remaining_inequality_indices A b :=
          (mem_remaining_inequality_indices_iff A b i).2 hi
        let j : ι := ⟨i, hi_remaining⟩
        have hj : centered_facet_functional xbar (normals (e j)) x ≤ 1 := hx (e j)
        have hrowdef : remaining_inequality_matrix A b j = A i := by
          ext k
          simp [j]
        let c : ℝ := (b i - A i ⬝ᵥ xbar)⁻¹
        have hj' : c * (A i ⬝ᵥ x) - c * (A i ⬝ᵥ xbar) ≤ 1 := by
          simpa [c, centered_facet_functional, normals, dotProduct_sub, smul_eq_mul, hrowdef] using
            hj
        have hrow : A i ⬝ᵥ x ≤ b i := by
          have hgap_pos : 0 < b i - A i ⬝ᵥ xbar := by
            exact MatrixPolyhedron.remainingRowSlack_pos_of_memInterior (A := A) (b := b) (xbar := xbar) (j := i)
              hxbar hi_remaining
          have hc_gap : c * (b i - A i ⬝ᵥ xbar) = 1 := by
            simpa [c] using inv_mul_cancel₀ (ne_of_gt hgap_pos)
          have hmul : c * (A i ⬝ᵥ x) ≤ c * b i := by
            linarith [hj', hc_gap]
          field_simp [c, ne_of_gt hgap_pos] at hmul
          exact hmul
        simpa [Matrix.mulVec] using hrow
  · constructor
    · intro i
      let j : ι := e.symm i
      have hj_facet :
          is_facet (primal_feasible_region A b) (active_constraint_face A b ({j.1} : Set (Fin m))) := by
        have hmem :
            active_constraint_face A b ({j.1} : Set (Fin m)) ∈
              {F : Set (Fin p → ℝ) | is_facet (primal_feasible_region A b) F} := by
          rw [hfacets]
          exact Set.mem_range.mpr ⟨j, rfl⟩
        simpa using hmem
      have hface_eq :
          centered_facet_face xbar (primal_feasible_region A b) (normals i) =
            active_constraint_face A b ({j.1} : Set (Fin m)) := by
        simpa [normals] using
          MatrixPolyhedron.centeredFacetFace_eq_activeConstraintFace
            (A := A) (b := b) (xbar := xbar) hxbar j
      have hj_facetOf :
          IsFacetOf (primal_feasible_region A b) (active_constraint_face A b ({j.1} : Set (Fin m))) := by
        have hj_props :=
          (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
            A b hnonempty
            (active_constraint_face A b ({j.1} : Set (Fin m)))
            (active_constraint_face_isExposed A b ({j.1} : Set (Fin m)))).1 hj_facet
        exact
          isFacetOf_iff.mpr
            ⟨hj_props.1, active_constraint_face_isExposed A b ({j.1} : Set (Fin m)), hj_props.2⟩
      rw [hface_eq]
      exact hj_facetOf
    · intro F hF
      rcases isFacetOf_iff.mp hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
      have hF_facet : is_facet (primal_feasible_region A b) F :=
        isFacet_of_nonempty_finrank_direction_affineSpan_add_one_eq
          A b F hF_exposed hF_nonempty hF_codim
      have hF_mem :
          F ∈ {F : Set (Fin p → ℝ) | is_facet (primal_feasible_region A b) F} := by
        simpa using hF_facet
      rw [hfacets] at hF_mem
      rcases hF_mem with ⟨j, rfl⟩
      refine ⟨e j, ?_, ?_⟩
      · -- The chosen normalized row recovers the original singleton active face.
        simpa [normals] using
          (MatrixPolyhedron.centeredFacetFace_eq_activeConstraintFace
            (A := A) (b := b) (xbar := xbar) hxbar j).symm
      · intro i hi
        have hface_eq_i :
            centered_facet_face xbar (primal_feasible_region A b) (normals i) =
              active_constraint_face A b ({(e.symm i).1} : Set (Fin m)) := by
          simpa [normals] using
            MatrixPolyhedron.centeredFacetFace_eq_activeConstraintFace
              (A := A) (b := b) (xbar := xbar) hxbar (e.symm i)
        have hSubtypeEq : e.symm i = j := by
          apply
            (activeConstraintFaceSingleton_injective_of_minimalRepresentation A b hminimal)
          calc
            active_constraint_face A b ({(e.symm i).1} : Set (Fin m))
                = centered_facet_face xbar (primal_feasible_region A b) (normals i) := hface_eq_i.symm
            _ = active_constraint_face A b ({j.1} : Set (Fin m)) := hi.symm
        simpa using congrArg e hSubtypeEq

/-- If every centered facet slope of `r` is strictly negative, then `r`
lies in the interior of the recession cone. -/
lemma IsCenteredFacetPresentation.mem_interior_recessionCone_of_neg
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {t : ℕ}
    {normals : Fin t → Fin p → ℝ}
    (hpresentation : IsCenteredFacetPresentation K xbar normals)
    {r : Fin p → ℝ}
    (hneg : ∀ i : Fin t, normals i ⬝ᵥ r < 0) :
    r ∈ interior (recessionCone ℝ K) := by
  let rhs : Fin t → ℝ := fun i : Fin t ↦ 1 + normals i ⬝ᵥ xbar
  have hxbar_mem : xbar ∈ K := IsCenteredFacetPresentation.center_mem hpresentation
  have hpoly_nonempty : (primal_feasible_region normals rhs).Nonempty := by
    refine ⟨xbar, ?_⟩
    simpa [rhs, hpresentation.eq_centered_polyhedron_of_normals,
      centered_polyhedron_of_normals_eq_polyhedron_le_set xbar normals] using hxbar_mem
  have hstrict :
      ∀ i : Fin t, (normals *ᵥ r) i < (0 : Fin t → ℝ) i := by
    intro i
    simpa [Matrix.mulVec] using hneg i
  have hr_matrix :
      r ∈ interior ({r : Fin p → ℝ | normals *ᵥ r ≤ 0}) := by
    -- The homogeneous row system has `r` as a strict interior point because every slope is
    -- negative.
    have hr_set :
        r ∈ interior {y : Fin p → ℝ | normals *ᵥ y ≤ (0 : Fin t → ℝ)} :=
      MatrixPolyhedron.strictRows_memInterior_polyhedronLeSet hstrict
    exact hr_set
  have hrec :
      recessionCone ℝ K = {r : Fin p → ℝ | normals *ᵥ r ≤ 0} := by
    calc
      recessionCone ℝ K = recessionCone ℝ (centered_polyhedron_of_normals xbar normals) := by
        rw [hpresentation.eq_centered_polyhedron_of_normals]
      _ = recessionCone ℝ (primal_feasible_region normals rhs) := by
        rw [centered_polyhedron_of_normals_eq_polyhedron_le_set xbar normals]
      _ = {r : Fin p → ℝ | normals *ᵥ r ≤ 0} := by
        rw [polyhedron_recessionCone_eq_homogeneous_solution_set normals rhs hpoly_nonempty]
  simpa [hrec] using hr_matrix
