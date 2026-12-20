/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExposedFace
public import ReasLib.Analysis.Convex.RecessionCone.AffineSubspace
import ReasLib.LinearAlgebra.AffineSolutionSet
import ReasLib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Minimal faces of real matrix polyhedra

Every minimal face is exposed and is a translate of the ambient
lineality submodule through any of its points. A nonempty exposed face
is minimal exactly when it is the full solution set of a subsystem
of row equalities whose matrix has the same rank as the full matrix.
In particular, an exposed face of lineality dimension is minimal,
and the family of minimal faces is finite.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Sections 3.10 and 3.12.
-/

open scoped Matrix

public section

variable {m n : ℕ}

/-- If a nonempty exposed face has the same affine-span direction
dimension as the ambient lineality space, then its affine direction is exactly the face
lineality submodule. -/
lemma affine_direction_eq_lineality_of_finrank_eq
    (P F : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hF_nonempty : F.Nonempty)
    (hF_exposed : IsExposed ℝ P F)
    (hF_dim :
      Module.finrank ℝ (affineSpan ℝ F).direction =
        Module.finrank ℝ (linealitySubmodule ℝ P)) :
    (affineSpan ℝ F).direction = linealitySubmodule ℝ F := by
  have hLineality :
      linealitySpace ℝ F = linealitySpace ℝ P :=
    linealitySpace_eq_of_nonempty_face hP_polyhedron hF_exposed hF_nonempty
  have hLinealitySubmodule :
      linealitySubmodule ℝ F = linealitySubmodule ℝ P := by
    -- The face and the ambient polyhedron have the same lineality space, so their submodules
    -- coincide after repackaging the carrier set as a submodule.
    ext r
    rw [mem_linealitySubmodule_iff, mem_linealitySubmodule_iff, hLineality]
  have hle :
      linealitySubmodule ℝ F ≤ (affineSpan ℝ F).direction :=
    linealitySubmodule_le_direction_of_nonempty_set hF_nonempty
  have hfinrank :
      Module.finrank ℝ (linealitySubmodule ℝ F) =
        Module.finrank ℝ (affineSpan ℝ F).direction := by
    -- Rewrite the ambient lineality dimension through the face lineality submodule.
    calc
      Module.finrank ℝ (linealitySubmodule ℝ F)
          = Module.finrank ℝ (linealitySubmodule ℝ P) := by
              rw [hLinealitySubmodule]
      _ = Module.finrank ℝ (affineSpan ℝ F).direction := hF_dim.symm
  -- Equal finite dimensions upgrade the inclusion to equality.
  exact (Submodule.eq_of_le_of_finrank_eq hle hfinrank).symm

/-- A nonempty exposed face of a polyhedron is minimal if its affine-span direction has
the same dimension as the ambient lineality space. -/
lemma minimal_face_of_exposed_face_finrank_eq_linealitySubmodule
    (P F : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hF_nonempty : F.Nonempty)
    (hF_exposed : IsExposed ℝ P F)
    (hF_dim :
      Module.finrank ℝ (affineSpan ℝ F).direction =
        Module.finrank ℝ (linealitySubmodule ℝ P)) :
    IsMinimalFaceOf ℝ P F := by
  have hdir :
      (affineSpan ℝ F).direction = linealitySubmodule ℝ F :=
    affine_direction_eq_lineality_of_finrank_eq
      P F hP_polyhedron hF_nonempty hF_exposed hF_dim
  rw [isMinimalFaceOf_iff]
  refine ⟨hF_nonempty, hF_exposed.isExtreme, ?_⟩
  intro G hG_nonempty hG_extreme hGF
  have hG_extreme_in_F : IsExtreme ℝ F G := by
    -- Restrict the ambient extremality to the exposed face `F`.
    exact hG_extreme.mono hF_exposed.isExtreme.subset hGF
  obtain ⟨x0, hx0G⟩ := hG_nonempty
  have hx0F : x0 ∈ F := hGF hx0G
  intro y hyF
  let r : Fin n → ℝ := y - x0
  have hy_dir : y -ᵥ x0 ∈ (affineSpan ℝ F).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ F hyF)
      (subset_affineSpan ℝ F hx0F)
  have hr_lin : r ∈ linealitySubmodule ℝ F := by
    -- The affine direction equality puts the displacement in the lineality of `F`.
    simpa [r, hdir, vsub_eq_sub] using hy_dir
  rw [mem_linealitySubmodule_iff, mem_linealitySpace_iff] at hr_lin
  have hmirror' : x0 + (-1 : ℝ) • r ∈ F := hr_lin hx0F (-1)
  have hmirror : x0 - r ∈ F := by
    simpa [sub_eq_add_neg] using hmirror'
  have hseg : x0 ∈ openSegment ℝ (x0 - r) (x0 + r) := by
    simpa [r] using (mem_openSegment_sub_add (𝕜 := ℝ) x0 r)
  have hy_in_G : x0 + r ∈ G :=
    hG_extreme_in_F.right_mem_of_mem_openSegment
      hmirror (by simpa [r] using hyF) hx0G hseg
  simpa [r] using hy_in_G

/-- Translating a point of a minimal face by any ambient lineality
direction stays inside that minimal face. -/
lemma point_translate_linealitySubmodule_subset_of_minimal_face
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_minimal : IsMinimalFaceOf ℝ (primal_feasible_region A b) F)
    (x0 : Fin n → ℝ)
    (hx0 : x0 ∈ F) :
    (AffineSubspace.mk' x0 (linealitySubmodule ℝ (primal_feasible_region A b)) :
      Set (Fin n → ℝ)) ⊆ F := by
  intro x hx
  have hx_dir : x - x0 ∈ linealitySubmodule ℝ (primal_feasible_region A b) := by
    -- Membership in the affine translate records that the displacement from `x0` is lineal.
    simpa [AffineSubspace.mem_mk'] using hx
  rw [mem_linealitySubmodule_iff, mem_linealitySpace_iff] at hx_dir
  have hx0P : x0 ∈ primal_feasible_region A b := hF_minimal.isExtreme.subset hx0
  have hleft : x0 - (x - x0) ∈ primal_feasible_region A b := by
    -- The ambient lineality direction keeps the polyhedron invariant in the negative direction.
    have hleft' : x0 + (-1 : ℝ) • (x - x0) ∈ primal_feasible_region A b := hx_dir hx0P (-1)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hleft'
  have hright : x0 + (x - x0) ∈ primal_feasible_region A b := by
    -- The same lineality direction also keeps the positive translate inside the polyhedron.
    simpa using hx_dir hx0P (1 : ℝ)
  have hsegment : x0 ∈ openSegment ℝ (x0 - (x - x0)) (x0 + (x - x0)) := by
    -- The base point sits in the open segment between its opposite lineality translates.
    simpa using (mem_openSegment_sub_add (𝕜 := ℝ) x0 (x - x0))
  have hxF : x0 + (x - x0) ∈ F :=
    hF_minimal.isExtreme.right_mem_of_mem_openSegment hleft hright hx0 hsegment
  -- Midpoint extremality upgrades the ambient lineality translate back into the minimal face.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hxF

/-- A nonempty exposed face that is a translate of the ambient lineality submodule is minimal. -/
private lemma translate_linealitySubmodule_isMinimalFaceOf
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_face : IsExposed ℝ (primal_feasible_region A b) F)
    (hF_nonempty : F.Nonempty)
    (x0 : Fin n → ℝ)
    (hF_eq :
      F = (AffineSubspace.mk' x0 (linealitySubmodule ℝ (primal_feasible_region A b)) :
        Set (Fin n → ℝ))) :
    IsMinimalFaceOf ℝ (primal_feasible_region A b) F := by
  have hPolyhedron : is_polyhedron (primal_feasible_region A b) := ⟨m, A, b, rfl⟩
  have hF_dim :
      Module.finrank ℝ (affineSpan ℝ F).direction =
        Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) := by
    -- Rewriting `F` as a translate makes its affine-span direction definitionally equal to the
    -- ambient lineality submodule.
    rw [hF_eq, AffineSubspace.affineSpan_coe, AffineSubspace.direction_mk']
  exact minimal_face_of_exposed_face_finrank_eq_linealitySubmodule
    (primal_feasible_region A b) F hPolyhedron hF_nonempty hF_face hF_dim

/-- If a point satisfies the rows indexed by `U` at equality but still
lies outside the feasible region of `A *ᵥ x ≤ b`, then some row outside `U` is strictly violated. -/
private lemma exists_violated_row_of_not_mem_polyhedron_on_universally_active_slice
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (U : Set (Fin m))
    {x : Fin n → ℝ}
    (hUx :
      (A.submatrix (Subtype.val : {i // i ∈ U} → Fin m) id) *ᵥ x =
        b ∘ (Subtype.val : {i // i ∈ U} → Fin m))
    (hx_not_mem : x ∉ primal_feasible_region A b) :
    ∃ j : Fin m, j ∉ U ∧ b j < (A *ᵥ x) j := by
  by_contra hno
  have hx_mem : x ∈ primal_feasible_region A b := by
    intro j
    by_cases hjU : j ∈ U
    · -- Rows from `U` are forced to hold at equality by the restricted system.
      let jj : {i // i ∈ U} := ⟨j, hjU⟩
      have hj_eq := congrArg (fun v ↦ v jj) hUx
      have hrow_eq : (A *ᵥ x) j = b j := by
        simpa [jj, Matrix.mulVec] using hj_eq
      exact le_of_eq hrow_eq
    · -- Any row outside `U` would contradict the assumption that no strict violation exists.
      have hnot_lt : ¬ b j < (A *ᵥ x) j := by
        intro hj_lt
        exact hno ⟨j, hjU, hj_lt⟩
      exact le_of_not_gt hnot_lt
  exact hx_not_mem hx_mem

/-- For a nonempty polyhedron, restricting its matrix to rows that preserve its rank also
preserves its kernel, which is the ambient lineality submodule. -/
lemma submatrix_kernel_eq_linealitySubmodule_of_rank_eq
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin m))
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (hI_rank :
      (A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id).rank = A.rank) :
    (A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id).mulVecLin.ker =
      linealitySubmodule ℝ (primal_feasible_region A b) := by
  let AI : Matrix {i // i ∈ I} (Fin n) ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id
  have hlineality_eq_ker :
      linealitySubmodule ℝ (primal_feasible_region A b) = A.mulVecLin.ker := by
    ext r
    rw [mem_linealitySubmodule_iff, LinearMap.mem_ker,
      linealitySpace_primal_feasible_region_eq_kernel A b hP_nonempty]
    simp
  have hlineality_le :
      linealitySubmodule ℝ (primal_feasible_region A b) ≤ AI.mulVecLin.ker := by
    intro r hr
    rw [LinearMap.mem_ker]
    have hrA : A *ᵥ r = 0 := by
      rw [mem_linealitySubmodule_iff,
        linealitySpace_primal_feasible_region_eq_kernel A b hP_nonempty] at hr
      exact hr
    -- Restricting a zero row-evaluation system to the selected rows preserves vanishing.
    ext i
    simpa [AI, Matrix.mulVec] using congrArg (fun v ↦ v i.1) hrA
  have hAI_finrank :
      Module.finrank ℝ AI.mulVecLin.ker = n - AI.rank := by
    simpa using finrank_matrix_kernel_eq_card_sub_rank AI
  have hlineality_finrank :
      Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) = n - A.rank := by
    calc
      Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b))
          = Module.finrank ℝ A.mulVecLin.ker := by
              rw [hlineality_eq_ker]
      _ = n - A.rank := by
            simpa using finrank_matrix_kernel_eq_card_sub_rank A
  have hfinrank_eq :
      Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) =
        Module.finrank ℝ AI.mulVecLin.ker := by
    rw [hlineality_finrank, hAI_finrank, hI_rank]
  -- Equal rank forces equal nullity, so the lineality submodule already exhausts the restricted
  -- kernel.
  exact (Submodule.eq_of_le_of_finrank_eq hlineality_le hfinrank_eq).symm

/-- If a segment parameter stays below the first hit time of row `i`,
then the row value along the segment is still at most `b i`. -/
private lemma row_eval_segment_le_of_le_hit_time
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {y0 x z : Fin n → ℝ}
    {i : Fin m}
    {t : ℝ}
    (hz : z = (1 - t) • y0 + t • x)
    (hy0_lt : (A *ᵥ y0) i < b i)
    (hx_gt : b i < (A *ᵥ x) i)
    (ht_le : t ≤ (b i - (A *ᵥ y0) i) / ((A *ᵥ x) i - (A *ᵥ y0) i)) :
    (A *ᵥ z) i ≤ b i := by
  have hden_pos : 0 < (A *ᵥ x) i - (A *ᵥ y0) i := by
    linarith
  have ht_mul :
      t * ((A *ᵥ x) i - (A *ᵥ y0) i) ≤ b i - (A *ᵥ y0) i := by
    exact (le_div_iff₀ hden_pos).mp ht_le
  have hz_row :
      (A *ᵥ z) i =
        (1 - t) * (A *ᵥ y0) i + t * (A *ᵥ x) i := by
    -- Expand the segment row by row using linearity of matrix-vector multiplication.
    rw [hz, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg]
  -- Repackage the row value as the base value plus the displacement toward `x`.
  rw [hz_row]
  have hz_row' :
      (1 - t) * (A *ᵥ y0) i + t * (A *ᵥ x) i =
        (A *ᵥ y0) i + t * ((A *ᵥ x) i - (A *ᵥ y0) i) := by
    ring
  rw [hz_row']
  linarith

/-- Among the finitely many non-universal rows violated by `x`, one
attains the earliest segment hit time from the globally strict base point `y0`. -/
private lemma exists_min_hit_row_on_segment_of_violated_finset
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (U : Set (Fin m))
    [DecidablePred fun r : Fin m ↦ r ∈ U]
    (y0 x : Fin n → ℝ)
    (hVx_nonempty :
      (Finset.univ.filter
        (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r)).Nonempty)
    (hy0_strict :
      ∀ r : Fin m, r ∉ U → (A *ᵥ y0) r < b r) :
    ∃ j : Fin m,
      j ∈ Finset.univ.filter
          (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r) ∧
        0 <
          (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j) ∧
        (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j) < 1 ∧
        ∀ r ∈ Finset.univ.filter
            (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r),
          (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j) ≤
            (b r - (A *ᵥ y0) r) / ((A *ᵥ x) r - (A *ᵥ y0) r) := by
  let Vx : Finset (Fin m) :=
    Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r)
  let τ : Fin m → ℝ :=
    fun r ↦ (b r - (A *ᵥ y0) r) / ((A *ᵥ x) r - (A *ᵥ y0) r)
  obtain ⟨j, hjVx, hjmin⟩ := Vx.exists_min_image τ (by simpa [Vx] using hVx_nonempty)
  have hjVx' :
      j ∈ Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r) := by
    simpa [Vx] using hjVx
  have hj_notU : j ∉ U := by
    exact (Finset.mem_filter.mp hjVx').2.1
  have hj_violate : b j < (A *ᵥ x) j := by
    exact (Finset.mem_filter.mp hjVx').2.2
  have hy0_lt : (A *ᵥ y0) j < b j := hy0_strict j hj_notU
  have hnum_pos : 0 < b j - (A *ᵥ y0) j := by
    linarith
  have hden_pos : 0 < (A *ᵥ x) j - (A *ᵥ y0) j := by
    linarith
  have hτ_pos : 0 < τ j := by
    -- The first-hit time is positive because the base point is strict on row `j`.
    exact div_pos hnum_pos hden_pos
  have hτ_lt_one : τ j < 1 := by
    -- The same row is already violated at `x`, so the hit happens before the segment endpoint.
    dsimp [τ]
    have hnum_lt_den : b j - (A *ᵥ y0) j < (A *ᵥ x) j - (A *ᵥ y0) j := by
      linarith
    exact (div_lt_one hden_pos).2 hnum_lt_den
  refine ⟨j, hjVx', ?_, ?_, ?_⟩
  · simpa [τ] using hτ_pos
  · simpa [τ] using hτ_lt_one
  · intro r hr
    simpa [Vx, τ] using hjmin r hr

/-- The earliest violated row on the segment from a globally strict base
point to an infeasible equality-slice point produces a point on the inserted active face. -/
private lemma mem_active_constraint_face_insert_of_first_hit_time
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I0 U : Set (Fin m))
    [DecidablePred fun r : Fin m ↦ r ∈ U]
    (hF_eq : F = active_constraint_face A b I0)
    (hU_def : U = {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i})
    {y0 x z : Fin n → ℝ}
    (hy0F : y0 ∈ F)
    (hy0_strict : ∀ r : Fin m, r ∉ U → (A *ᵥ y0) r < b r)
    (hxU :
      (A.submatrix (Subtype.val : {i // i ∈ U} → Fin m) id) *ᵥ x =
        b ∘ (Subtype.val : {i // i ∈ U} → Fin m))
    {j : Fin m}
    (hjVx :
      j ∈ Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r))
    (ht_pos :
      0 <
        (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j))
    (ht_lt_one :
      (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j) < 1)
    (ht_min :
      ∀ r ∈ Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r),
        (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j) ≤
          (b r - (A *ᵥ y0) r) / ((A *ᵥ x) r - (A *ᵥ y0) r))
    (hz :
      z =
        (1 - (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j)) • y0 +
          ((b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j)) • x) :
    z ∈ active_constraint_face A b (insert j I0) := by
  let τ : ℝ := (b j - (A *ᵥ y0) j) / ((A *ᵥ x) j - (A *ᵥ y0) j)
  have hz' : z = (1 - τ) • y0 + τ • x := by
    simpa [τ] using hz
  have ht_pos' : 0 < τ := by
    simpa [τ] using ht_pos
  have ht_lt_one' : τ < 1 := by
    simpa [τ] using ht_lt_one
  have ht_nonneg : 0 ≤ τ := le_of_lt ht_pos'
  have h_one_sub_nonneg : 0 ≤ 1 - τ := by
    linarith
  have hy0_face : y0 ∈ active_constraint_face A b I0 := by
    simpa [hF_eq] using hy0F
  have hI0_subset_U : I0 ⊆ U := by
    intro i hiI
    have hi_universal : ∀ y ∈ F, (A *ᵥ y) i = b i := by
      intro y hyF
      have hy_face : y ∈ active_constraint_face A b I0 := by
        simpa [hF_eq] using hyF
      exact (mem_active_constraint_face_iff.mp hy_face).1 i hiI
    simpa [hU_def] using hi_universal
  have hxU_eq (i : Fin m) (hiU : i ∈ U) : (A *ᵥ x) i = b i := by
    let ii : {r // r ∈ U} := ⟨i, hiU⟩
    have hii := congrArg (fun v ↦ v ii) hxU
    simpa [ii, Matrix.mulVec] using hii
  have hy0_eq_U (i : Fin m) (hiU : i ∈ U) : (A *ᵥ y0) i = b i := by
    have hi_universal : ∀ y ∈ F, (A *ᵥ y) i = b i := by
      simpa [hU_def] using hiU
    exact hi_universal y0 hy0F
  have hz_row (i : Fin m) :
      (A *ᵥ z) i = (1 - τ) * (A *ᵥ y0) i + τ * (A *ᵥ x) i := by
    -- Expand the segment point rowwise once so every branch can reuse the same formula.
    rw [hz', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg]
  have hj_notU : j ∉ U := (Finset.mem_filter.mp hjVx).2.1
  have hj_violate : b j < (A *ᵥ x) j := (Finset.mem_filter.mp hjVx).2.2
  have hy0_lt_j : (A *ᵥ y0) j < b j := hy0_strict j hj_notU
  have hden_pos_j : 0 < (A *ᵥ x) j - (A *ᵥ y0) j := by
    linarith
  have hτ_mul :
      τ * ((A *ᵥ x) j - (A *ᵥ y0) j) = b j - (A *ᵥ y0) j := by
    -- The chosen hit time is exactly the parameter at which row `j` reaches equality.
    dsimp [τ]
    field_simp [ne_of_gt hden_pos_j]
  refine (mem_active_constraint_face_iff).2 ?_
  constructor
  · intro i hi_insert
    by_cases hij : i = j
    · subst i
      rw [hz_row j]
      calc
        (1 - τ) * (A *ᵥ y0) j + τ * (A *ᵥ x) j
            = (A *ᵥ y0) j + τ * ((A *ᵥ x) j - (A *ᵥ y0) j) := by ring
        _ = b j := by
              rw [hτ_mul]
              ring
    · have hiI0 : i ∈ I0 := by
        simpa [hij] using hi_insert
      have hiU : i ∈ U := hI0_subset_U hiI0
      have hy0_eq : (A *ᵥ y0) i = b i := (mem_active_constraint_face_iff.mp hy0_face).1 i hiI0
      have hx_eq : (A *ᵥ x) i = b i := hxU_eq i hiU
      rw [hz_row i, hy0_eq, hx_eq]
      ring
  · intro i hi_insert
    by_cases hiVx :
        i ∈ Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r)
    · have hi_notU : i ∉ U := (Finset.mem_filter.mp hiVx).2.1
      have hi_violate : b i < (A *ᵥ x) i := (Finset.mem_filter.mp hiVx).2.2
      exact
        row_eval_segment_le_of_le_hit_time
          A b hz' (hy0_strict i hi_notU) hi_violate (ht_min i hiVx)
    · by_cases hiU : i ∈ U
      · have hy0_eq : (A *ᵥ y0) i = b i := hy0_eq_U i hiU
        have hx_eq : (A *ᵥ x) i = b i := hxU_eq i hiU
        rw [hz_row i, hy0_eq, hx_eq]
        ring_nf
        nlinarith
      · have hy0_le : (A *ᵥ y0) i ≤ b i := le_of_lt (hy0_strict i hiU)
        have hx_le : (A *ᵥ x) i ≤ b i := by
          have hnot_violate : ¬ b i < (A *ᵥ x) i := by
            intro hi_violate
            exact hiVx (Finset.mem_filter.mpr ⟨by simp, hiU, hi_violate⟩)
          exact le_of_not_gt hnot_violate
        rw [hz_row i]
        nlinarith [hy0_le, hx_le, ht_nonneg, h_one_sub_nonneg]

/-- Every point on the universally active equality slice of a minimal
face is feasible for the ambient polyhedron. -/
private lemma universally_active_solution_mem_polyhedron_of_minimal_face
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I0 U : Set (Fin m))
    [DecidablePred fun r : Fin m ↦ r ∈ U]
    (hF_minimal : IsMinimalFaceOf ℝ (primal_feasible_region A b) F)
    (hF_eq : F = active_constraint_face A b I0)
    (hU_def : U = {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i})
    {x : Fin n → ℝ}
    (hxU :
      (A.submatrix (Subtype.val : {i // i ∈ U} → Fin m) id) *ᵥ x =
        b ∘ (Subtype.val : {i // i ∈ U} → Fin m)) :
    x ∈ primal_feasible_region A b := by
  by_contra hx_not_mem
  rcases
      exists_strict_point_on_all_nonuniversal_rows
        A b F I0 hF_minimal.nonempty hF_eq with
    ⟨y0, hy0F, hy0_strict_raw⟩
  have hy0_strict : ∀ r : Fin m, r ∉ U → (A *ᵥ y0) r < b r := by
    intro r hr_notU
    have hr_not_universal :
        r ∉ {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i} := by
      simpa [hU_def] using hr_notU
    exact hy0_strict_raw r hr_not_universal
  rcases
      exists_violated_row_of_not_mem_polyhedron_on_universally_active_slice
        A b U hxU hx_not_mem with
    ⟨j, hj_notU, hj_violate⟩
  let Vx : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ b r < (A *ᵥ x) r)
  have hVx_nonempty : Vx.Nonempty := by
    refine ⟨j, ?_⟩
    exact Finset.mem_filter.mpr ⟨by simp, hj_notU, hj_violate⟩
  rcases
      exists_min_hit_row_on_segment_of_violated_finset
        A b U y0 x (by simpa [Vx] using hVx_nonempty) hy0_strict with
    ⟨j0, hj0Vx, hj0_pos, hj0_lt_one, hj0_min⟩
  let z : Fin n → ℝ :=
    (1 - (b j0 - (A *ᵥ y0) j0) / ((A *ᵥ x) j0 - (A *ᵥ y0) j0)) • y0 +
      ((b j0 - (A *ᵥ y0) j0) / ((A *ᵥ x) j0 - (A *ᵥ y0) j0)) • x
  have hz_insert :
      z ∈ active_constraint_face A b (insert j0 I0) := by
    -- The earliest-hit row turns the boundary point into a point of the inserted active face.
    refine
      mem_active_constraint_face_insert_of_first_hit_time
        A b F I0 U hF_eq hU_def hy0F hy0_strict hxU hj0Vx hj0_pos hj0_lt_one hj0_min ?_
    rfl
  have hj0_not_universal : ¬ ∀ y ∈ F, (A *ᵥ y) j0 = b j0 := by
    have hj0_notU : j0 ∉ U := (Finset.mem_filter.mp hj0Vx).2.1
    simpa [hU_def] using hj0_notU
  have hproper :
      active_constraint_face A b (insert j0 I0) ⊂ F :=
    active_constraint_face_insert_ssubset_of_not_universally_active
      A b F I0 j0 hF_eq hj0_not_universal
  have hF_subset_insert :
      F ⊆ active_constraint_face A b (insert j0 I0) :=
    IsMinimalFaceOf.minimal
      (𝕜 := ℝ)
      (P := primal_feasible_region A b)
      (F := F)
      (G := active_constraint_face A b (insert j0 I0))
      hF_minimal
      ⟨z, hz_insert⟩
      (active_constraint_face_isExposed A b (insert j0 I0)).isExtreme
      hproper.subset
  have hEq :
      active_constraint_face A b (insert j0 I0) = F :=
    Set.Subset.antisymm hproper.subset hF_subset_insert
  exact hproper.ne hEq

/-- Every minimal face of a real matrix polyhedron is exposed. -/
lemma minimal_face_isExposed_of_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_minimal : IsMinimalFaceOf ℝ (primal_feasible_region A b) F) :
    IsExposed ℝ (primal_feasible_region A b) F := by
  classical
  let P : Set (Fin n → ℝ) := primal_feasible_region A b
  let S : Set (Set (Fin n → ℝ)) := {E : Set (Fin n → ℝ) | IsExposed ℝ P E ∧ F ⊆ E}
  have hP_polyhedron : is_polyhedron P := by
    exact ⟨m, A, b, rfl⟩
  have hS_finite : S.Finite := by
    -- Only finitely many exposed faces of a polyhedron can contain the fixed minimal face `F`.
    exact (polyhedron_finite_faces hP_polyhedron).subset fun E hE ↦ hE.1
  have hP_mem : P ∈ S := by
    constructor
    · exact IsExposed.refl P
    · intro x hxF
      exact (IsMinimalFaceOf.subset (𝕜 := ℝ) hF_minimal) hxF
  obtain ⟨E, _, hEmin_raw⟩ := Set.Finite.exists_le_minimal hS_finite hP_mem
  have hEmin : Minimal (fun G : Set (Fin n → ℝ) ↦ IsExposed ℝ P G ∧ F ⊆ G) E := by
    simpa [S] using hEmin_raw
  have hE_exposed : IsExposed ℝ P E := hEmin.prop.1
  have hFE : F ⊆ E := hEmin.prop.2
  by_cases hEF : E = F
  · -- The minimal exposed superset collapses to `F`, so `F` itself is exposed.
    simpa [P, hEF] using hE_exposed
  · obtain ⟨x, hxF⟩ := hF_minimal.nonempty
    have hxE : x ∈ E := hFE hxF
    have hE_nonempty : E.Nonempty := ⟨x, hxE⟩
    obtain ⟨I0, hE_eq⟩ := exists_eq_active_constraint_face_of_isExposed A b E hE_exposed hE_nonempty
    let U : Set (Fin m) := {i : Fin m | ∀ y ∈ E, (A *ᵥ y) i = b i}
    have hF_extreme_in_E : IsExtreme ℝ E F := by
      -- Restrict the ambient minimal-face extremality to the current exposed superset `E`.
      exact hF_minimal.isExtreme.mono hE_exposed.subset hFE
    by_cases hx_strict : ∀ j : Fin m, j ∉ U → (A *ᵥ x) j < b j
    · have hE_subset_F :
          E ⊆ F :=
        active_constraint_face_subset_of_extreme_mem_strict_point
          A b E F I0 U hE_eq rfl hF_extreme_in_E hxF hx_strict
      exact False.elim (hEF (Set.Subset.antisymm hE_subset_F hFE))
    · have hx_face : x ∈ active_constraint_face A b I0 := by
        simpa [hE_eq] using hxE
      have hI0_subset_U : I0 ⊆ U := by
        intro i hiI
        have hi_universal : ∀ y ∈ E, (A *ᵥ y) i = b i := by
          intro y hyE
          have hy_face : y ∈ active_constraint_face A b I0 := by
            simpa [hE_eq] using hyE
          exact (mem_active_constraint_face_iff.mp hy_face).1 i hiI
        simpa [U] using hi_universal
      push Not at hx_strict
      rcases hx_strict with ⟨j, hj_notU, hj_not_lt⟩
      have hj_notI0 : j ∉ I0 := by
        intro hjI
        exact hj_notU (hI0_subset_U hjI)
      have hx_le_j : (A *ᵥ x) j ≤ b j :=
        (mem_active_constraint_face_iff.mp hx_face).2 j hj_notI0
      have hx_eq_j : (A *ᵥ x) j = b j := by
        exact le_antisymm hx_le_j hj_not_lt
      have hx_insert : x ∈ active_constraint_face A b (insert j I0) := by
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
      have hj_not_universal : ¬ ∀ y ∈ E, (A *ᵥ y) j = b j := by
        simpa [U] using hj_notU
      have hproper :
          active_constraint_face A b (insert j I0) ⊂ E :=
        active_constraint_face_insert_ssubset_of_not_universally_active
          A b E I0 j hE_eq hj_not_universal
      have hInter_nonempty : (F ∩ active_constraint_face A b (insert j I0)).Nonempty := by
        exact ⟨x, hxF, hx_insert⟩
      have hInter_extreme :
          IsExtreme ℝ P (F ∩ active_constraint_face A b (insert j I0)) := by
        -- Intersect the minimal face with the inserted active face to keep a nonempty extreme
        -- subset of the ambient polyhedron.
        exact hF_minimal.isExtreme.inter (active_constraint_face_isExposed A b (insert j I0)).isExtreme
      have hF_subset_insert : F ⊆ active_constraint_face A b (insert j I0) := by
        have hF_subset_inter :
            F ⊆ F ∩ active_constraint_face A b (insert j I0) :=
          IsMinimalFaceOf.minimal (𝕜 := ℝ) hF_minimal hInter_nonempty hInter_extreme
            Set.inter_subset_left
        intro z hzF
        exact (hF_subset_inter hzF).2
      have hInsert_mem :
          IsExposed ℝ P (active_constraint_face A b (insert j I0)) ∧
            F ⊆ active_constraint_face A b (insert j I0) := by
        exact ⟨active_constraint_face_isExposed A b (insert j I0), hF_subset_insert⟩
      have hEq :
          active_constraint_face A b (insert j I0) = E :=
        Minimal.eq_of_subset hEmin hInsert_mem hproper.subset
      exact False.elim (hproper.ne hEq)

/-- A nonempty exposed face of `{x | A *ᵥ x ≤ b}` is minimal exactly when it is the full
solution set of a subsystem of row equalities whose coefficient matrix has the same rank as `A`. -/
theorem isMinimalFaceOf_iff_exists_eq_submatrix_solution_set_and_rank
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_face : IsExposed ℝ (primal_feasible_region A b) F)
    (hF_nonempty : F.Nonempty) :
    IsMinimalFaceOf ℝ (primal_feasible_region A b) F ↔
      ∃ I : Set (Fin m),
        F = {x : Fin n → ℝ |
          A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id *ᵥ x =
            b ∘ (Subtype.val : {i // i ∈ I} → Fin m)} ∧
          (A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id).rank = A.rank := by
  classical
  constructor
  · intro hF_minimal
    obtain ⟨I0, hI0_eq⟩ := exists_eq_active_constraint_face_of_isExposed A b F hF_face hF_nonempty
    let U : Set (Fin m) := {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i}
    let AU : Matrix {i // i ∈ U} (Fin n) ℝ :=
      A.submatrix (Subtype.val : {i // i ∈ U} → Fin m) id
    have hI0_subset_U : I0 ⊆ U := by
      intro i hiI
      show ∀ y ∈ F, (A *ᵥ y) i = b i
      intro y hyF
      have hy_face : y ∈ active_constraint_face A b I0 := by
        simpa [hI0_eq] using hyF
      exact (mem_active_constraint_face_iff.mp hy_face).1 i hiI
    have hslice_subset_polyhedron :
        {x : Fin n → ℝ | AU *ᵥ x = b ∘ (Subtype.val : {i // i ∈ U} → Fin m)} ⊆
          primal_feasible_region A b := by
      intro x hx
      exact
        universally_active_solution_mem_polyhedron_of_minimal_face
          A b F I0 U hF_minimal hI0_eq rfl hx
    have hF_eq_slice :
        F = {x : Fin n → ℝ | AU *ᵥ x = b ∘ (Subtype.val : {i // i ∈ U} → Fin m)} := by
      ext x
      constructor
      · intro hxF
        ext i
        -- Every point of the face satisfies every universally active row at equality.
        exact i.2 x hxF
      · intro hxSlice
        have hxP : x ∈ primal_feasible_region A b := hslice_subset_polyhedron hxSlice
        have hxFace : x ∈ active_constraint_face A b I0 := by
          refine (mem_active_constraint_face_iff).2 ?_
          constructor
          · intro i hiI
            let ii : {r // r ∈ U} := ⟨i, hI0_subset_U hiI⟩
            have hii := congrArg (fun v ↦ v ii) hxSlice
            simpa [AU, ii, Matrix.mulVec] using hii
          · intro i hiI
            exact hxP i
        simpa [hI0_eq] using hxFace
    obtain ⟨x0, hx0F⟩ := hF_nonempty
    have hx0_slice :
        AU *ᵥ x0 = b ∘ (Subtype.val : {i // i ∈ U} → Fin m) := by
      change x0 ∈ {x : Fin n → ℝ | AU *ᵥ x = b ∘ (Subtype.val : {i // i ∈ U} → Fin m)}
      simpa [hF_eq_slice] using hx0F
    have hF_translate :
        F = (AffineSubspace.mk' x0 AU.mulVecLin.ker : Set (Fin n → ℝ)) := by
      calc
        F = {x : Fin n → ℝ | AU *ᵥ x = b ∘ (Subtype.val : {i // i ∈ U} → Fin m)} := hF_eq_slice
        _ = (AffineSubspace.mk' x0 AU.mulVecLin.ker : Set (Fin n → ℝ)) := by
              exact
                matrix_solution_set_eq_point_translate_ker_of_mem
                  AU
                  (b ∘ (Subtype.val : {i // i ∈ U} → Fin m))
                  hx0_slice
    have hlineality_F_eq_AUker :
        linealitySubmodule ℝ F = AU.mulVecLin.ker := by
      rw [hF_translate, linealitySubmodule_affineSubspace_mk']
    have hlineality_F_eq_P :
        linealitySubmodule ℝ F = linealitySubmodule ℝ (primal_feasible_region A b) := by
      ext r
      rw [mem_linealitySubmodule_iff, mem_linealitySubmodule_iff,
        linealitySpace_eq_of_nonempty_face (P := primal_feasible_region A b) ⟨m, A, b, rfl⟩ hF_face ⟨x0, hx0F⟩]
    have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x0, hF_face.subset hx0F⟩
    have hlineality_P_eq_Aker :
        linealitySubmodule ℝ (primal_feasible_region A b) = A.mulVecLin.ker := by
      ext r
      rw [mem_linealitySubmodule_iff, LinearMap.mem_ker,
        linealitySpace_primal_feasible_region_eq_kernel A b hP_nonempty]
      simp
    have hAU_finrank :
        Module.finrank ℝ AU.mulVecLin.ker = n - AU.rank := by
      simpa using finrank_matrix_kernel_eq_card_sub_rank AU
    have hA_finrank :
        Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) = n - A.rank := by
      calc
        Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b))
            = Module.finrank ℝ A.mulVecLin.ker := by
                rw [hlineality_P_eq_Aker]
        _ = n - A.rank := by
              simpa using finrank_matrix_kernel_eq_card_sub_rank A
    have hsub_eq :
        n - AU.rank = n - A.rank := by
      calc
        n - AU.rank = Module.finrank ℝ AU.mulVecLin.ker := by
            symm
            exact hAU_finrank
        _ = Module.finrank ℝ (linealitySubmodule ℝ F) := by
              rw [hlineality_F_eq_AUker]
        _ = Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) := by
              rw [hlineality_F_eq_P]
        _ = n - A.rank := hA_finrank
    have hI_rank : AU.rank = A.rank := by
      have hAU_rank_le : AU.rank ≤ n := by
        simpa using Matrix.rank_le_card_width AU
      have hA_rank_le : A.rank ≤ n := Matrix.rank_le_width A
      omega
    exact ⟨U, hF_eq_slice, hI_rank⟩
  · rintro ⟨I, hI_eq, hI_rank⟩
    let AI : Matrix {i // i ∈ I} (Fin n) ℝ :=
      A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id
    obtain ⟨x0, hx0⟩ := hF_nonempty
    have hx0_AI :
        AI *ᵥ x0 = b ∘ (Subtype.val : {i // i ∈ I} → Fin m) := by
      change x0 ∈ {x : Fin n → ℝ | AI *ᵥ x = b ∘ (Subtype.val : {i // i ∈ I} → Fin m)}
      simpa [AI, hI_eq] using hx0
    have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x0, hF_face.subset hx0⟩
    have hkernel :
        AI.mulVecLin.ker = linealitySubmodule ℝ (primal_feasible_region A b) :=
      submatrix_kernel_eq_linealitySubmodule_of_rank_eq A b I hP_nonempty hI_rank
    have hF_translate :
        F = (AffineSubspace.mk' x0 (linealitySubmodule ℝ (primal_feasible_region A b)) :
          Set (Fin n → ℝ)) := by
      calc
        F = {x : Fin n → ℝ | AI *ᵥ x = b ∘ (Subtype.val : {i // i ∈ I} → Fin m)} := by
              simpa [AI] using hI_eq
        _ = (AffineSubspace.mk' x0 AI.mulVecLin.ker : Set (Fin n → ℝ)) := by
              exact
                matrix_solution_set_eq_point_translate_ker_of_mem
                  AI
                  (b ∘ (Subtype.val : {i // i ∈ I} → Fin m))
                  hx0_AI
        _ = (AffineSubspace.mk' x0 (linealitySubmodule ℝ (primal_feasible_region A b)) :
              Set (Fin n → ℝ)) := by
              rw [hkernel]
    exact
      translate_linealitySubmodule_isMinimalFaceOf
        A b F hF_face ⟨x0, hx0⟩ x0 hF_translate

/-- Every minimal face of a real matrix polyhedron is the affine translate of the ambient
lineality submodule through any point of the face. -/
theorem minimalFace_eq_point_translate_linealitySubmodule
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_minimal : IsMinimalFaceOf ℝ (primal_feasible_region A b) F)
    (x0 : Fin n → ℝ)
    (hx0 : x0 ∈ F) :
    F = (AffineSubspace.mk' x0 (linealitySubmodule ℝ (primal_feasible_region A b)) :
      Set (Fin n → ℝ)) := by
  have hF_face : IsExposed ℝ (primal_feasible_region A b) F :=
    minimal_face_isExposed_of_polyhedron A b F hF_minimal
  have hF_nonempty : F.Nonempty := hF_minimal.nonempty
  obtain ⟨I, hI_eq, hI_rank⟩ :=
    (isMinimalFaceOf_iff_exists_eq_submatrix_solution_set_and_rank
      A b F hF_face hF_nonempty).mp hF_minimal
  let AI : Matrix {i // i ∈ I} (Fin n) ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ I} → Fin m) id
  have hx0_AI : AI *ᵥ x0 = b ∘ (Subtype.val : {i // i ∈ I} → Fin m) := by
    -- The chosen base point belongs to the equality slice produced by part (1).
    have hx0_slice :
        x0 ∈ {x : Fin n → ℝ |
          AI *ᵥ x = b ∘ (Subtype.val : {i // i ∈ I} → Fin m)} := by
      simpa [AI, hI_eq] using hx0
    simpa [AI] using hx0_slice
  have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x0, hF_minimal.isExtreme.subset hx0⟩
  have hkernel :
      AI.mulVecLin.ker = linealitySubmodule ℝ (primal_feasible_region A b) :=
    submatrix_kernel_eq_linealitySubmodule_of_rank_eq A b I hP_nonempty hI_rank
  -- The equality slice is the translate of the restricted kernel through `x0`.
  calc
    F = {x : Fin n → ℝ | AI *ᵥ x = b ∘ (Subtype.val : {i // i ∈ I} → Fin m)} := by
          simpa [AI] using hI_eq
    _ = (AffineSubspace.mk' x0 AI.mulVecLin.ker : Set (Fin n → ℝ)) := by
          exact
            matrix_solution_set_eq_point_translate_ker_of_mem
              AI
              (b ∘ (Subtype.val : {i // i ∈ I} → Fin m))
              hx0_AI
    _ = (AffineSubspace.mk' x0 (linealitySubmodule ℝ (primal_feasible_region A b)) :
          Set (Fin n → ℝ)) := by
          rw [hkernel]

/-- A real matrix polyhedron has only finitely many minimal faces. -/
lemma polyhedron_finite_minimalFaces
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Set.Finite {F : Set (Fin n → ℝ) | IsMinimalFaceOf ℝ (primal_feasible_region A b) F} := by
  -- Minimal faces form a subfamily of the finite family of exposed faces.
  have hP : is_polyhedron (primal_feasible_region A b) := is_polyhedron_iff.mpr ⟨m, A, b, rfl⟩
  refine (polyhedron_finite_faces hP).subset ?_
  intro F hF_minimal
  exact minimal_face_isExposed_of_polyhedron A b F hF_minimal

/-- The difference `z - x` of two points on the same minimal face of a real matrix polyhedron
belongs to its lineality space. -/
lemma minimalFace_point_sub_mem_linealitySpace
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_minimal : IsMinimalFaceOf ℝ (primal_feasible_region A b) F)
    {x z : Fin n → ℝ}
    (hx : x ∈ F)
    (hz : z ∈ F) :
    z - x ∈ linealitySpace ℝ (primal_feasible_region A b) := by
  have htranslate := minimalFace_eq_point_translate_linealitySubmodule A b F hF_minimal x hx
  rw [htranslate] at hz
  exact mem_linealitySubmodule_iff.mp (AffineSubspace.mem_mk'.mp hz)
