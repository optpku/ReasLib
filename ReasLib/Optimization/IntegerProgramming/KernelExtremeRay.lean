/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.ExtremeRay
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
public import ReasLib.LinearAlgebra.Matrix.Subdeterminant
public import ReasLib.Optimization.LinearProgramming.StandardForm
public import ReasLib.Optimization.MixedInteger
import ReasLib.LinearAlgebra.Matrix.Kernel
import ReasLib.LinearAlgebra.PrimitiveIntegerVector
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded integer generators of nonnegative kernel rays

Each extreme ray of the cone `A x = 0`, `x ≥ 0` for an integer matrix `A`
has a primitive integer generator with all coordinates between zero and the
largest absolute square subdeterminant of `A`. The proof selects independent
active rows, obtains a kernel vector from determinant bounds, and divides by
its coordinate gcd. The resulting bounded box gives a finite family of
representatives for the extreme rays.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

open scoped Matrix BigOperators IntegerVectorNotation

namespace LinearProgramming

variable {m n : ℕ}

/-- The real coercion of an integer vector belongs to `ℤ^n`. -/
private lemma intCastVector_mem_integerVectors
    (z : Fin n → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈ ℤ^n := by
  -- The coercion map itself is the witnessing integer vector.
  exact mem_integerVectors_iff.mpr ⟨z, rfl⟩

/-- A nonzero integer vector remains nonzero after coercion to `ℝ`. -/
private lemma intCastVector_ne_zero
    {z : Fin n → ℤ}
    (hz : z ≠ 0) :
    (fun i ↦ (z i : ℝ)) ≠ 0 := by
  -- Coordinatewise coercion reflects zero because `Int.cast` into `ℝ` is injective.
  intro hcast
  apply hz
  ext i
  have hi : (z i : ℝ) = (0 : ℝ) := by
    simpa using congrFun hcast i
  exact_mod_cast hi

/-- A nonzero point of the nonnegative kernel cone has a positive
coordinate. -/
private lemma exists_positive_coordinate_of_mem_nonnegative_kernel_cone
    (A : Matrix (Fin m) (Fin n) ℤ)
    {x : Fin n → ℝ}
    (hx : x ∈ LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0)
    (hx_ne : x ≠ 0) :
    ∃ j : Fin n, 0 < x j := by
  -- Only the coordinatewise nonnegativity part is needed to upgrade a nonzero coordinate to
  -- a positive one.
  have hx_nonneg : 0 ≤ x := (LinearProgramming.mem_standardEqualityForm_iff.mp hx).2
  by_contra hpos
  apply hx_ne
  ext j
  by_cases hj : x j = 0
  · exact hj
  · have hzero_ne : (0 : ℝ) ≠ x j := by
      intro h0
      exact hj h0.symm
    have hxj_pos : 0 < x j := lt_of_le_of_ne (hx_nonneg j) hzero_ne
    exact False.elim (hpos ⟨j, hxj_pos⟩)

/-- Every extreme ray of the nonnegative kernel cone has a positive
coordinate. -/
private lemma exists_positive_coordinate_of_kernel_extremeRay
    (A : Matrix (Fin m) (Fin n) ℤ)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfCone (LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0) r) :
    ∃ j : Fin n, 0 < r j := by
  -- First place the extreme generator in the cone, then apply the previous nonzero-vector lemma.
  have hr_mem :
      r ∈ LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0 :=
    IsExtremeRayOfCone.mem hr
  have hr_ne : r ≠ 0 := extremeRay_ne_zero hr
  exact exists_positive_coordinate_of_mem_nonnegative_kernel_cone A hr_mem hr_ne

/-- The integer constraint matrix obtained by stacking `A`, `-A`, and `-I`
represents the equations `A x = 0` and the inequalities `x ≥ 0`. -/
@[expose] def nonnegativeKernelConstraintMatrix
    (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin ((m + m) + n)) (Fin n) ℤ :=
  let equalities : Matrix (Fin (m + m)) (Fin n) ℤ :=
    (Matrix.fromRows A (-A)).reindex finSumFinEquiv (Equiv.refl _)
  (Matrix.fromRows equalities (-(1 : Matrix (Fin n) (Fin n) ℤ))).reindex
    finSumFinEquiv (Equiv.refl _)

/-- Membership in the stacked inequality region is exactly membership in
the nonnegative kernel cone `LinearProgramming.standardEqualityForm (A.map _) 0`. -/
lemma mem_nonnegativeKernelConstraintPolyhedron_iff
    (A : Matrix (Fin m) (Fin n) ℤ)
    {x : Fin n → ℝ} :
    x ∈ primal_feasible_region
          ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
          (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) ↔
      x ∈ LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0 := by
  rw [mem_primal_feasible_region_iff, LinearProgramming.mem_standardEqualityForm_iff]
  constructor
  · intro hx
    constructor
    · ext i
      -- The paired `A` and `-A` rows force every equality row to vanish.
      have hi_le :
          (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
              (Fin.castAdd n (Fin.castAdd m i)) ≤ 0 := hx (Fin.castAdd n (Fin.castAdd m i))
      have hi_neg_le :
          (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
              (Fin.castAdd n (Fin.natAdd m i)) ≤ 0 := hx (Fin.castAdd n (Fin.natAdd m i))
      have hAi_le : ((A.map (Int.castRingHom ℝ)) *ᵥ x) i ≤ 0 := by
        simpa [nonnegativeKernelConstraintMatrix, Matrix.mulVec, dotProduct] using hi_le
      have hAi_ge : 0 ≤ ((A.map (Int.castRingHom ℝ)) *ᵥ x) i := by
        have hneg_row :
            (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
                (Fin.castAdd n (Fin.natAdd m i)) =
              -((A.map (Int.castRingHom ℝ)) *ᵥ x) i := by
          have hrow_matrix :
              ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
                  (Fin.castAdd n (Fin.natAdd m i)) =
                ((-A).map (Int.castRingHom ℝ)) i := by
            have houter :
                finSumFinEquiv.symm (Fin.castAdd n (Fin.natAdd m i)) =
                  Sum.inl (i.addNat m) := by
              apply finSumFinEquiv.injective
              simp
            have hinner :
                finSumFinEquiv.symm (i.addNat m) = Sum.inr i := by
              apply finSumFinEquiv.injective
              simp
            ext j
            simpa [nonnegativeKernelConstraintMatrix, houter, hinner]
          have hrow_eq :
              (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
                  (Fin.castAdd n (Fin.natAdd m i)) =
                (((-A).map (Int.castRingHom ℝ)) *ᵥ x) i := by
            simpa [Matrix.mulVec, dotProduct] using
              congrArg (fun row : Fin n → ℝ ↦ dotProduct row x) hrow_matrix
          have hneg_map :
              ((-A).map (Int.castRingHom ℝ)) = -(A.map (Int.castRingHom ℝ)) := by
            ext j k
            simp
          calc
            (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
                (Fin.castAdd n (Fin.natAdd m i))
                = (((-A).map (Int.castRingHom ℝ)) *ᵥ x) i := hrow_eq
            _ = ((-(A.map (Int.castRingHom ℝ))) *ᵥ x) i := by rw [hneg_map]
            _ = -((A.map (Int.castRingHom ℝ)) *ᵥ x) i := by
                  simpa using congrFun (Matrix.neg_mulVec x (A.map (Int.castRingHom ℝ))) i
        have hneg : -((A.map (Int.castRingHom ℝ)) *ᵥ x) i ≤ 0 := by
          rw [← hneg_row]
          exact hi_neg_le
        linarith
      exact le_antisymm hAi_le hAi_ge
    · intro j
      -- The `-I` block is equivalent to coordinatewise nonnegativity.
      have hj_le :
          (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
              (Fin.natAdd (m + m) j) ≤ 0 := hx (Fin.natAdd (m + m) j)
      have hnegx : -x j ≤ 0 := by
        have hneg_coord :
            (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
                (Fin.natAdd (m + m) j) = -x j := by
          have hcoord_matrix :
              ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
                  (Fin.natAdd (m + m) j) =
                -((1 : Matrix (Fin n) (Fin n) ℝ)) j := by
            have houter :
                finSumFinEquiv.symm (Fin.natAdd (m + m) j) = Sum.inr j := by
              apply finSumFinEquiv.injective
              simp
            ext k
            by_cases hjk : j = k
            · subst hjk
              simp [nonnegativeKernelConstraintMatrix, houter]
            · simp [nonnegativeKernelConstraintMatrix, houter, Matrix.one_apply, hjk]
          have hcoord_eq :
              (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
                  (Fin.natAdd (m + m) j) =
                -(((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) j) := by
            simpa [Matrix.mulVec, dotProduct] using
              congrArg (fun row : Fin n → ℝ ↦ dotProduct row x) hcoord_matrix
          calc
            (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x)
                (Fin.natAdd (m + m) j)
                = -((((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) *ᵥ x) j) := by
                    simpa using hcoord_eq
            _ = -x j := by
                  simpa using congrArg Neg.neg (congrFun (Matrix.one_mulVec x) j)
        rw [hneg_coord] at hj_le
        exact hj_le
      have hxj_nonneg : 0 ≤ x j := by
        linarith
      exact hxj_nonneg
  · rintro ⟨hx_eq, hx_nonneg⟩ i
    -- Split the stacked system into an `A` row, a `-A` row, or a `-I` row.
    cases houter : finSumFinEquiv.symm i with
    | inl r =>
        cases hinner : finSumFinEquiv.symm r with
        | inl iA =>
            have hAi : ((A.map (Int.castRingHom ℝ)) *ᵥ x) iA = 0 := by
              simpa using congrFun hx_eq iA
            simpa [nonnegativeKernelConstraintMatrix, houter, hinner, Matrix.mulVec, dotProduct]
              using hAi.le
        | inr iNegA =>
            have hAi : ((A.map (Int.castRingHom ℝ)) *ᵥ x) iNegA = 0 := by
              simpa using congrFun hx_eq iNegA
            have hnegAi : -((A.map (Int.castRingHom ℝ)) *ᵥ x) iNegA ≤ 0 := by
              linarith
            simpa [nonnegativeKernelConstraintMatrix, houter, hinner, Matrix.mulVec, dotProduct]
              using hnegAi
    | inr j =>
        have hnegx : -x j ≤ 0 := by
          have hxj_nonneg : 0 ≤ x j := hx_nonneg j
          linarith
        have hneg_coord :
            (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x) i = -x j := by
          have hcoord_matrix :
              ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) i =
                -((1 : Matrix (Fin n) (Fin n) ℝ)) j := by
            ext k
            by_cases hjk : j = k
            · subst hjk
              simp [nonnegativeKernelConstraintMatrix, houter]
            · simp [nonnegativeKernelConstraintMatrix, houter, Matrix.one_apply, hjk]
          have hcoord_eq :
              (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x) i =
                -(((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) j) := by
            simpa [Matrix.mulVec, dotProduct] using
              congrArg (fun row : Fin n → ℝ ↦ dotProduct row x) hcoord_matrix
          calc
            (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ x) i
                = -((((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) *ᵥ x) j) := by
                    simpa using hcoord_eq
            _ = -x j := by
                  simpa using congrArg Neg.neg (congrFun (Matrix.one_mulVec x) j)
        rw [hneg_coord]
        exact hnegx

/-- The nonnegative kernel cone is exactly the stacked polyhedron
defined by `nonnegativeKernelConstraintMatrix A`. -/
lemma standardEqualityForm_eq_kernelConstraintPolyhedron
    (A : Matrix (Fin m) (Fin n) ℤ) :
    LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0 =
      primal_feasible_region
        ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
        (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) := by
  ext x
  simpa using (mem_nonnegativeKernelConstraintPolyhedron_iff A (x := x)).symm

/-- The stacked nonnegative kernel region is pointed because a lineality
direction would have to be both coordinatewise nonnegative and coordinatewise nonpositive. -/
lemma nonnegativeKernelConstraintPolyhedron_pointed
    (A : Matrix (Fin m) (Fin n) ℤ) :
    is_pointed ℝ
      (primal_feasible_region
        ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
        (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))) := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro d hd
  have hzero_mem :
      (0 : Fin n → ℝ) ∈
        primal_feasible_region
          ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
          (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) := by
    exact (mem_nonnegativeKernelConstraintPolyhedron_iff A (x := 0)).2 (by
      simp [LinearProgramming.mem_standardEqualityForm_iff])
  have hd_mem :
      d ∈ primal_feasible_region
        ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
        (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) := by
    simpa using (mem_linealitySpace_iff.mp hd) hzero_mem (1 : ℝ)
  have hnegd_mem :
      -d ∈ primal_feasible_region
        ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
        (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) := by
    simpa using (mem_linealitySpace_iff.mp hd) hzero_mem (-1 : ℝ)
  have hd_nonneg :
      0 ≤ d := (LinearProgramming.mem_standardEqualityForm_iff.mp
        ((standardEqualityForm_eq_kernelConstraintPolyhedron A).symm ▸ hd_mem)).2
  have hnegd_nonneg :
      0 ≤ -d := (LinearProgramming.mem_standardEqualityForm_iff.mp
        ((standardEqualityForm_eq_kernelConstraintPolyhedron A).symm ▸ hnegd_mem)).2
  ext j
  have hj_nonpos : d j ≤ 0 := by
    simpa using hnegd_nonneg j
  exact le_antisymm hj_nonpos (hd_nonneg j)

/-- The stacked inequality region with zero right-hand side is its own recession cone. -/
lemma recessionCone_eq_kernelConstraintPolyhedron
    (A : Matrix (Fin m) (Fin n) ℤ) :
    recessionCone ℝ
        (primal_feasible_region
          ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
          (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))) =
      primal_feasible_region
        ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
        (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) := by
  have hnonempty :
      (primal_feasible_region
          ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ))
          (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))).Nonempty := by
    refine ⟨0, ?_⟩
    exact (mem_nonnegativeKernelConstraintPolyhedron_iff A (x := 0)).2 (by
      simp [LinearProgramming.mem_standardEqualityForm_iff])
  exact polyhedron_recessionCone_eq_homogeneous_solution_set _ _ hnonempty

/-- Every extreme ray of the nonnegative kernel cone determines
`n - 1` active linearly independent rows of the stacked inequality region. -/
lemma exists_independent_active_rows_of_kernel_extremeRay
    (A : Matrix (Fin m) (Fin n) ℤ)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfCone (LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0) r) :
    ∃ I : Fin (n - 1) ↪ Fin ((m + m) + n),
      (∀ i : Fin (n - 1),
        (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ r) (I i) = 0) ∧
        LinearIndependent ℝ
          (fun i : Fin (n - 1) ↦
            ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) (I i)) := by
  let M : Matrix (Fin ((m + m) + n)) (Fin n) ℝ :=
    (nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)
  have hpoly :
      LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0 =
        primal_feasible_region M (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ)) := by
    -- The nonnegative kernel cone is exactly the zero-right-hand-side stacked polyhedron.
    simpa [M] using standardEqualityForm_eq_kernelConstraintPolyhedron A
  have hnonempty :
      (primal_feasible_region M (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))).Nonempty := by
    refine ⟨0, ?_⟩
    exact (mem_nonnegativeKernelConstraintPolyhedron_iff A (x := 0)).2 (by
      simp [LinearProgramming.mem_standardEqualityForm_iff])
  have hr_poly : IsExtremeRayOfPolyhedron
      (primal_feasible_region M (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))) r := by
    rw [isExtremeRayOfPolyhedron_iff]
    have hr_owner :
        IsExtremeRayOfCone
          (primal_feasible_region M (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))) r := by
      rw [← hpoly]
      exact hr
    rw [recessionCone_eq_kernelConstraintPolyhedron A]
    exact hr_owner
  obtain ⟨j, hrj_pos⟩ := exists_positive_coordinate_of_kernel_extremeRay A hr
  have hr_extreme_slice :
      r ∈
        (primal_feasible_region (Matrix.coneCoordinateSliceMatrix M j) (Matrix.coneCoordinateSliceRhs r j)).extremePoints
          ℝ :=
    Matrix.extremePoint_coneCoordinateSlice M (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))
      hnonempty hr_poly j (ne_of_gt hrj_pos)
  obtain ⟨J, hJ_active, hJ_linearIndependent⟩ :=
    Matrix.exists_independent_active_rows_of_extremePoint
      (Matrix.coneCoordinateSliceMatrix M j) (Matrix.coneCoordinateSliceRhs r j)
      (Matrix.extremeRay_mem_coneCoordinateSlice M (fun _ : Fin ((m + m) + n) ↦ (0 : ℝ))
        hnonempty hr_poly j)
      hr_extreme_slice
  exact
    Matrix.exists_independent_rows_of_coordinateSlice
      M j (ne_of_gt hrj_pos) J hJ_active hJ_linearIndependent

/-- Any vector on the line spanned by `r` can be oriented onto the ray
generated by `r` after possibly flipping its sign. -/
private lemma sameRay_or_sameRay_neg_of_mem_span_singleton
    {r s : Fin n → ℝ}
    (hs_span : s ∈ Submodule.span ℝ ({r} : Set (Fin n → ℝ))) :
    SameRay ℝ r s ∨ SameRay ℝ r (-s) := by
  rcases Submodule.mem_span_singleton.mp hs_span with ⟨μ, rfl⟩
  -- The line witness is already a scalar multiple of `r`; only the sign of the scalar matters.
  by_cases hμ : 0 ≤ μ
  · -- A nonnegative scalar leaves the vector on the same ray.
    exact Or.inl (SameRay.sameRay_nonneg_smul_right r hμ)
  · have hnegμ : 0 ≤ -μ := by linarith
    -- A negative scalar becomes nonnegative after flipping the resulting vector.
    exact Or.inr (by simpa [neg_smul] using (SameRay.sameRay_nonneg_smul_right r hnegμ))

/-- Once an integer vector is on the same real ray as a point of the
nonnegative kernel cone, every integer coordinate is nonnegative. -/
private lemma intCastVector_nonneg_of_sameRay
    (A : Matrix (Fin m) (Fin n) ℤ)
    {r : Fin n → ℝ}
    (hr_mem : r ∈ LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0)
    (hr_ne : r ≠ 0)
    {z : Fin n → ℤ}
    (hsame : SameRay ℝ r (fun i ↦ (z i : ℝ))) :
    ∀ i : Fin n, 0 ≤ z i := by
  have hr_nonneg : 0 ≤ r := (LinearProgramming.mem_standardEqualityForm_iff.mp hr_mem).2
  obtain ⟨μ, hμ_nonneg, hz_eq⟩ := hsame.exists_nonneg_left hr_ne
  intro i
  have hz_cast_nonneg : 0 ≤ (z i : ℝ) := by
    -- The same-ray scaling writes the casted integer vector as a nonnegative multiple of `r`.
    calc
      0 ≤ μ * r i := mul_nonneg hμ_nonneg (hr_nonneg i)
      _ = ((fun j ↦ (z j : ℝ)) i) := by
            simpa [Pi.smul_apply, smul_eq_mul] using congrFun hz_eq i
  exact_mod_cast hz_cast_nonneg

/-- An integer kernel witness for the selected stacked rows lies on the
line spanned by the extreme-ray generator. -/
private lemma intKernelWitness_mem_span_singleton
    (A : Matrix (Fin m) (Fin n) ℤ)
    {r : Fin n → ℝ}
    (hr_ne : r ≠ 0)
    (I : Fin (n - 1) ↪ Fin ((m + m) + n))
    (hI_active : ∀ i : Fin (n - 1),
      (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ r) (I i) = 0)
    (hI_linearIndependent : LinearIndependent ℝ
      (fun i : Fin (n - 1) ↦ ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) (I i)))
    {z : Fin n → ℤ}
    (hz_zero : ((nonnegativeKernelConstraintMatrix A).submatrix I id) *ᵥ z = 0) :
    (fun i ↦ (z i : ℝ)) ∈ Submodule.span ℝ ({r} : Set (Fin n → ℝ)) := by
  -- Cast the selected-row integer kernel relation to `ℝ`, then invoke the existing line lemma.
  refine Matrix.mem_span_singleton_of_selected_rows_zero
    (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)))
    hr_ne I hI_active hI_linearIndependent ?_
  intro i
  have hi_int : (((nonnegativeKernelConstraintMatrix A).submatrix I id) *ᵥ z) i = 0 := by
    simpa using congrFun hz_zero i
  have hi_real :
      ((((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ
          (fun j ↦ (z j : ℝ))) (I i)) = 0 := by
    calc
      ((((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ
            (fun j ↦ (z j : ℝ))) (I i))
          = (((((nonnegativeKernelConstraintMatrix A).submatrix I id).map (Int.castRingHom ℝ)) *ᵥ
                (fun j ↦ (z j : ℝ))) i) := by
              simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      _ = ((((nonnegativeKernelConstraintMatrix A).submatrix I id) *ᵥ z) i : ℝ) := by
            simp [Matrix.mulVec, dotProduct]
      _ = 0 := by
            exact_mod_cast hi_int
  exact hi_real

/-- Orient a bounded integral line witness onto the nonnegative ray of
the extreme-ray generator. -/
private lemma exists_boundedGenerator_of_intKernelWitness
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : Matrix.IsLargestAbsSubdeterminant A Δ)
    {r : Fin n → ℝ}
    (hr_mem : r ∈ LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0)
    (hr_ne : r ≠ 0)
    (I : Fin (n - 1) ↪ Fin ((m + m) + n))
    (hI_active : ∀ i : Fin (n - 1),
      (((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) *ᵥ r) (I i) = 0)
    (hI_linearIndependent : LinearIndependent ℝ
      (fun i : Fin (n - 1) ↦ ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) (I i)))
    {z : Fin n → ℤ}
    (hz_ne : z ≠ 0)
    (hz_zero : ((nonnegativeKernelConstraintMatrix A).submatrix I id) *ᵥ z = 0)
    (hz_abs : ∀ i : Fin n, |z i| ≤ Δ) :
    ∃ z' : Fin n → ℤ,
      SameRay ℝ r (fun i ↦ (z' i : ℝ)) ∧
        z' ≠ 0 ∧
        ∀ i : Fin n, 0 ≤ z' i ∧ z' i ≤ Δ := by
  have hs_span :
      (fun i ↦ (z i : ℝ)) ∈ Submodule.span ℝ ({r} : Set (Fin n → ℝ)) :=
    intKernelWitness_mem_span_singleton
      A hr_ne I hI_active hI_linearIndependent hz_zero
  rcases sameRay_or_sameRay_neg_of_mem_span_singleton hs_span with hsame | hsame
  · -- When the line witness already points along the ray, use nonnegativity plus `|z i| ≤ Δ`.
    have hz_nonneg :
        ∀ i : Fin n, 0 ≤ z i :=
      intCastVector_nonneg_of_sameRay A hr_mem hr_ne hsame
    refine ⟨z, hsame, hz_ne, ?_⟩
    intro i
    have hz_abs_i : |z i| ≤ Δ := hz_abs i
    rw [abs_of_nonneg (hz_nonneg i)] at hz_abs_i
    exact ⟨hz_nonneg i, hz_abs_i⟩
  · -- Flipping the sign preserves the absolute-value bound and orients the vector along the ray.
    let z' : Fin n → ℤ := fun i ↦ -z i
    have hcast : (fun i ↦ (z' i : ℝ)) = -(fun i ↦ (z i : ℝ)) := by
      funext i
      simp only [z', Int.cast_neg, Pi.neg_apply]
    have hsame' : SameRay ℝ r (fun i ↦ (z' i : ℝ)) := by
      rw [hcast]
      exact hsame
    have hz'_ne : z' ≠ 0 := by
      intro hz'_zero
      apply hz_ne
      ext i
      have hi : z' i = 0 := by simpa using congrFun hz'_zero i
      exact neg_eq_zero.mp (by simpa [z'] using hi)
    have hz'_nonneg :
        ∀ i : Fin n, 0 ≤ z' i :=
      intCastVector_nonneg_of_sameRay A hr_mem hr_ne hsame'
    refine ⟨z', hsame', hz'_ne, ?_⟩
    intro i
    have hz'_abs_i : |z' i| ≤ Δ := by
      simpa [z'] using hz_abs i
    rw [abs_of_nonneg (hz'_nonneg i)] at hz'_abs_i
    exact ⟨hz'_nonneg i, hz'_abs_i⟩

/-- Every square submatrix of the stacked constraint matrix has absolute determinant at most
the largest absolute square minor of the original integer matrix. -/
lemma abs_subdet_le_of_kernelConstraintMatrix
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : Matrix.IsLargestAbsSubdeterminant A Δ)
    {k : ℕ}
    (rows : Fin k ↪ Fin ((m + m) + n))
    (cols : Fin k ↪ Fin n) :
    |(((nonnegativeKernelConstraintMatrix A).submatrix rows cols).det)| ≤ Δ := by
  classical
  let equalities : Matrix (Fin (m + m)) (Fin n) ℤ :=
    (Matrix.fromRows A (-A)).reindex finSumFinEquiv (Equiv.refl _)
  let stacked : Matrix (Sum (Fin (m + m)) (Fin n)) (Fin n) ℤ :=
    Matrix.fromRows equalities (-(1 : Matrix (Fin n) (Fin n) ℤ))
  let rowsSum : Fin k ↪ Sum (Fin (m + m)) (Fin n) :=
    ⟨fun i ↦ finSumFinEquiv.symm (rows i), by
      intro i j hij
      apply rows.injective
      exact by simpa using congrArg finSumFinEquiv hij⟩
  have hsub :
      ((nonnegativeKernelConstraintMatrix A).submatrix rows cols) =
        stacked.submatrix rowsSum cols := by
    -- Rewrite the selected minor back to the unreindexed stacked matrix.
    ext i j
    simp [nonnegativeKernelConstraintMatrix, equalities, stacked, rowsSum, Matrix.submatrix_apply]
  have hstack :
      ∀ {s : ℕ} (selectedRows : Fin s ↪ Sum (Fin (m + m)) (Fin n))
        (selectedCols : Fin s ↪ Fin n),
        |((stacked.submatrix selectedRows selectedCols).det)| ≤ Δ := by
    intro s
    induction s with
    | zero =>
        intro selectedRows selectedCols
        -- The empty selected minor has determinant `1`, so the universal `1 ≤ Δ` bound applies.
        simpa using Matrix.IsLargestAbsSubdeterminant.one_le A Δ hΔ
    | succ s ih =>
        intro selectedRows selectedCols
        -- peel off selected `-I` rows first, and only then compare the
        -- surviving equality-block minor with a square subdeterminant of `A`.
        by_cases hbottom : ∃ i : Fin (s + 1), ∃ j : Fin n, selectedRows i = Sum.inr j
        · rcases hbottom with ⟨i, j, hrowi⟩
          let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ :=
            stacked.submatrix selectedRows selectedCols
          by_cases hcol : ∃ x : Fin (s + 1), selectedCols x = j
          · rcases hcol with ⟨x, hx⟩
            let rowsTail : Fin s ↪ Sum (Fin (m + m)) (Fin n) :=
              ⟨fun t ↦ selectedRows (i.succAbove t), by
                intro a b hab
                exact Fin.succAbove_right_injective (selectedRows.injective hab)⟩
            let colsTail : Fin s ↪ Fin n :=
              ⟨fun t ↦ selectedCols (x.succAbove t), by
                intro a b hab
                exact Fin.succAbove_right_injective (selectedCols.injective hab)⟩
            have hminor :
                M.submatrix i.succAbove x.succAbove =
                  stacked.submatrix rowsTail colsTail := by
              ext a b
              simp [M, rowsTail, colsTail]
            have hmain_entry : M i x = -1 := by
              -- The chosen `-I` row meets the chosen column in exactly one entry equal to `-1`.
              simp [M, stacked, hrowi, hx]
            have hother_entry : ∀ y : Fin (s + 1), y ≠ x → M i y = 0 := by
              intro y hy
              have hy_ne : j ≠ selectedCols y := by
                intro hy_eq
                apply hy
                exact selectedCols.injective (hy_eq.symm.trans hx.symm)
              simp [M, stacked, hrowi, hy_ne, Matrix.one_apply]
            have hdet_expand := Matrix.det_succ_row M i
            rw [Fintype.sum_eq_single x] at hdet_expand
            · calc
                |M.det| = |(M.submatrix i.succAbove x.succAbove).det| := by
                  rw [hdet_expand, hmain_entry]
                  simp
                _ = |((stacked.submatrix rowsTail colsTail).det)| := by rw [hminor]
                _ ≤ Δ := ih rowsTail colsTail
            · intro y hy
              rw [hother_entry y hy]
              simp
          · have hzero_row : ∀ y : Fin (s + 1), M i y = 0 := by
              intro y
              have hy_ne : j ≠ selectedCols y := by
                intro hy_eq
                exact hcol ⟨y, hy_eq.symm⟩
              -- If the selected `-I` row misses every chosen column, it becomes a zero row.
              simp [M, stacked, hrowi, hy_ne, Matrix.one_apply]
            have hdet_zero : M.det = 0 :=
              Matrix.det_eq_zero_of_row_eq_zero i hzero_row
            simpa [M, hdet_zero] using Matrix.IsLargestAbsSubdeterminant.nonneg A Δ hΔ
        · have htop : ∀ i : Fin (s + 1), ∃ r : Fin (m + m), selectedRows i = Sum.inl r := by
            intro i
            cases hrow : selectedRows i with
            | inl r =>
                exact ⟨r, rfl⟩
            | inr j =>
                exact False.elim (hbottom ⟨i, j, hrow⟩)
          choose rowsEq hrowsEq using htop
          have hrowsEq_inj : Function.Injective rowsEq := by
            intro a b hab
            apply selectedRows.injective
            rw [hrowsEq a, hrowsEq b, hab]
          let rowsEqEmb : Fin (s + 1) ↪ Fin (m + m) := ⟨rowsEq, hrowsEq_inj⟩
          let rowsEqSum : Fin (s + 1) ↪ Sum (Fin m) (Fin m) :=
            ⟨fun t ↦ finSumFinEquiv.symm (rowsEqEmb t), by
              intro a b hab
              apply rowsEqEmb.injective
              exact by simpa using congrArg finSumFinEquiv hab⟩
          have htop_sub :
              stacked.submatrix selectedRows selectedCols =
                equalities.submatrix rowsEqEmb selectedCols := by
            -- With no selected `-I` rows left, the stacked minor is already an equality-block minor.
            ext a b
            simpa [stacked, rowsEqEmb] using
              congrArg (fun row ↦ stacked row (selectedCols b)) (hrowsEq a)
          have hequalities :
              equalities.submatrix rowsEqEmb selectedCols =
                (Matrix.fromRows A (-A)).submatrix rowsEqSum selectedCols := by
            -- Undo the reindexing of the equality block before comparing with `A`.
            ext a b
            simp [equalities, rowsEqEmb, rowsEqSum, Matrix.submatrix_apply]
          calc
            |((stacked.submatrix selectedRows selectedCols).det)|
                = |(((Matrix.fromRows A (-A)).submatrix rowsEqSum selectedCols).det)| := by
                    rw [htop_sub, hequalities]
            _ ≤ Δ :=
              Matrix.abs_subdet_le_of_signedRows A Δ hΔ rowsEqSum selectedCols
  calc
    |(((nonnegativeKernelConstraintMatrix A).submatrix rows cols).det)|
        = |((stacked.submatrix rowsSum cols).det)| := by rw [hsub]
    _ ≤ Δ := hstack rowsSum cols

/-- Selected active rows of the stacked constraint matrix yield a
nonzero bounded integer kernel witness. -/
lemma exists_boundedIntegralKernelWitness_of_selectedRows
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : Matrix.IsLargestAbsSubdeterminant A Δ)
    (hn : 0 < n)
    (I : Fin (n - 1) ↪ Fin ((m + m) + n))
    (hI_linearIndependent : LinearIndependent ℝ
      (fun i : Fin (n - 1) ↦ ((nonnegativeKernelConstraintMatrix A).map (Int.castRingHom ℝ)) (I i))) :
    ∃ z : Fin n → ℤ,
      z ≠ 0 ∧
        ((nonnegativeKernelConstraintMatrix A).submatrix I id) *ᵥ z = 0 ∧
        ∀ i : Fin n, |z i| ≤ Δ := by
  classical
  cases n with
  | zero =>
      omega
  | succ n =>
      let MZ : Matrix (Fin n) (Fin (n + 1)) ℤ :=
        (nonnegativeKernelConstraintMatrix A).submatrix I id
      let MR : Matrix (Fin n) (Fin (n + 1)) ℝ := MZ.map (Int.castRingHom ℝ)
      have hrows : LinearIndependent ℝ MR.row := by
        -- The selected active rows are exactly the rows of the rectangular selected matrix.
        exact hI_linearIndependent
      obtain ⟨pivot, hBunit⟩ := Matrix.exists_isUnit_deleteColumn_of_row_independent MR hrows
      let BZ : Matrix (Fin n) (Fin n) ℤ := MZ.submatrix id (Fin.succAbove pivot)
      let rhs : Fin n → ℤ := fun i ↦ MZ i pivot
      let z : Fin (n + 1) → ℤ := Fin.insertNth pivot BZ.det (fun i ↦ -(BZ.cramer rhs i))
      have hBdet_real_ne : (MR.submatrix id (Fin.succAbove pivot)).det ≠ 0 := by
        exact ((Matrix.isUnit_iff_isUnit_det (A := MR.submatrix id (Fin.succAbove pivot))).mp
          hBunit).ne_zero
      have hBdet_int_ne : BZ.det ≠ 0 := by
        -- Transport nonvanishing of the selected determinant back from `ℝ` to `ℤ`.
        intro hdet_zero
        apply hBdet_real_ne
        rw [show (MR.submatrix id (Fin.succAbove pivot)).det = (BZ.det : ℝ) by
          exact
            (RingHom.map_det (Int.castRingHom ℝ) (MZ.submatrix id (Fin.succAbove pivot))).symm]
        exact_mod_cast hdet_zero
      have hz_spec : z ≠ 0 ∧ MZ *ᵥ z = 0 := by
        -- The deleted-column Cramer vector closes the rectangular kernel equation.
        simpa [MZ, BZ, rhs, z] using Matrix.deletedColumnCramerKernelWitness MZ pivot hBdet_int_ne
      refine ⟨z, hz_spec.1, hz_spec.2, ?_⟩
      intro j
      by_cases hj : j = pivot
      · subst j
        -- The pivot coordinate is the determinant of the deleted square block.
        simp only [z, Fin.insertNth_apply_same]
        exact
          abs_subdet_le_of_kernelConstraintMatrix A Δ hΔ
            (rows := I) (cols := Fin.succAboveEmb pivot)
      · rcases Fin.exists_succAbove_eq hj with ⟨s, rfl⟩
        let colsFun : Fin n → Fin (n + 1) := fun t ↦ if h : t = s then pivot else pivot.succAbove t
        let cols : Fin n ↪ Fin (n + 1) :=
          ⟨colsFun, by
            intro t₁ t₂ hcols
            by_cases ht₁ : t₁ = s
            · by_cases ht₂ : t₂ = s
              · simpa [ht₁, ht₂]
              · have : pivot = pivot.succAbove t₂ := by simpa [colsFun, ht₁, ht₂] using hcols
                exact False.elim (Fin.succAbove_ne pivot t₂ this.symm)
            · by_cases ht₂ : t₂ = s
              · have : pivot = pivot.succAbove t₁ := by simpa [colsFun, ht₁, ht₂] using hcols.symm
                exact False.elim (Fin.succAbove_ne pivot t₁ this.symm)
              · apply pivot.succAboveEmb.injective
                simpa [colsFun, ht₁, ht₂] using hcols⟩
        have hupdate :
            BZ.updateCol s rhs = MZ.submatrix id cols := by
          -- Replacing one deleted column by the pivot column is exactly another square submatrix.
          ext i t
          by_cases ht : t = s
          · subst ht
            simp [BZ, rhs, cols, colsFun]
          · simp [BZ, rhs, cols, colsFun, ht]
        have hcramer_abs : |BZ.cramer rhs s| ≤ Δ := by
          -- Each Cramer coordinate is the determinant of one square submatrix of the selected rows.
          calc
            |BZ.cramer rhs s| = |(BZ.updateCol s rhs).det| := by rw [Matrix.cramer_apply]
            _ = |((MZ.submatrix id cols).det)| := by rw [hupdate]
            _ ≤ Δ := by
                  exact
                    abs_subdet_le_of_kernelConstraintMatrix A Δ hΔ
                      (rows := I) (cols := cols)
        simpa [z, Fin.insertNth_apply_succAbove, abs_neg] using hcramer_abs

/-- Every extreme ray of the nonnegative kernel of an integer matrix has a nonzero integer
generator with coordinates in `[0, Δ]`, where `Δ` is the largest absolute square minor. -/
lemma exists_boundedIntegralGenerator_of_extremeRay
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : Matrix.IsLargestAbsSubdeterminant A Δ)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfCone (LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0) r) :
    ∃ z : Fin n → ℤ,
      SameRay ℝ r (fun i ↦ (z i : ℝ)) ∧
        z ≠ 0 ∧
        ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ Δ := by
  have hr_mem :
      r ∈ LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0 :=
    IsExtremeRayOfCone.mem hr
  have hr_ne : r ≠ 0 := extremeRay_ne_zero hr
  have hn : 0 < n := by
    by_contra hn_pos
    have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hn_pos
    subst hn_zero
    apply hr_ne
    ext i
    exact Fin.elim0 i
  obtain ⟨I, hI_active, hI_linearIndependent⟩ :=
    exists_independent_active_rows_of_kernel_extremeRay A hr
  obtain ⟨z, hz_ne, hz_zero, hz_abs⟩ :=
    exists_boundedIntegralKernelWitness_of_selectedRows
      A Δ hΔ hn I hI_linearIndependent
  -- once the bounded integer kernel witness is available, only orientation onto
  -- the extreme ray and the conversion from `|z i| ≤ Δ` to `[0, Δ]` remain.
  exact
    exists_boundedGenerator_of_intKernelWitness
      A Δ hΔ hr_mem hr_ne I hI_active hI_linearIndependent hz_ne hz_zero hz_abs

/-- Every extreme ray of the nonnegative kernel cone has a primitive
integral generator whose coordinates lie in `[0, Δ]`. -/
lemma exists_boundedPrimitiveGenerator_of_extremeRay
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : Matrix.IsLargestAbsSubdeterminant A Δ)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfCone (LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0) r) :
    ∃ z : Fin n → ℤ,
      SameRay ℝ r (fun i ↦ (z i : ℝ)) ∧
        z ≠ 0 ∧
        (∀ i : Fin n, 0 ≤ z i ∧ z i ≤ Δ) ∧
        Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) = 1 := by
  obtain ⟨z, hsame, hz_ne, hz_bounds⟩ :=
    exists_boundedIntegralGenerator_of_extremeRay A Δ hΔ hr
  set gN : ℕ := Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) with hgN
  let zPrimitive : Fin n → ℤ := fun i ↦ z i / gN
  have hg_pos : 0 < gN := by
    -- The coordinate gcd of a nonzero integer vector is positive.
    simpa [hgN] using PrimitiveIntegerVector.coordinate_gcd_pos z hz_ne
  have hz_dvd : ∀ i : Fin n, (gN : ℤ) ∣ z i := by
    -- Each coordinate is divisible by the coordinate gcd.
    intro i
    rw [Int.natCast_dvd]
    simpa [hgN] using
      (Finset.gcd_dvd (b := i) (f := fun j : Fin n ↦ Int.natAbs (z j)) (by simp))
  have hz_sameRay_primitive :
      SameRay ℝ (fun i ↦ (z i : ℝ)) (fun i ↦ (zPrimitive i : ℝ)) := by
    -- Dividing by the positive coordinate gcd keeps the vector on the same real ray.
    have hcast_eq :
        (fun i ↦ (z i : ℝ)) = (gN : ℝ) • (fun i ↦ (zPrimitive i : ℝ)) := by
      ext i
      calc
        (z i : ℝ) = (((gN : ℤ) * zPrimitive i : ℤ) : ℝ) := by
          simpa [zPrimitive] using congrArg (fun t : ℤ ↦ (t : ℝ)) (Int.mul_ediv_cancel' (hz_dvd i)).symm
        _ = (gN : ℝ) * (zPrimitive i : ℝ) := by
          norm_num
        _ = ((gN : ℝ) • (fun j ↦ (zPrimitive j : ℝ))) i := by
          simp [Pi.smul_apply, smul_eq_mul]
    rw [hcast_eq]
    exact SameRay.sameRay_pos_smul_left (fun i ↦ (zPrimitive i : ℝ)) (by exact_mod_cast hg_pos)
  have hsamePrimitive : SameRay ℝ r (fun i ↦ (zPrimitive i : ℝ)) := by
    -- Compose the geometric same-ray witness with the positive gcd rescaling.
    exact SameRay.trans hsame hz_sameRay_primitive
      (fun hz_zero ↦ False.elim ((intCastVector_ne_zero hz_ne) hz_zero))
  have hzPrimitive_ne : zPrimitive ≠ 0 := by
    -- A positive rescaling of a nonzero vector cannot become zero after dividing by the gcd.
    intro hzPrimitive_zero
    apply hz_ne
    ext i
    calc
      z i = (gN : ℤ) * zPrimitive i := by
        simpa [zPrimitive] using (Int.mul_ediv_cancel' (hz_dvd i)).symm
      _ = 0 := by simp [hzPrimitive_zero]
  have hzPrimitive_bounds : ∀ i : Fin n, 0 ≤ zPrimitive i ∧ zPrimitive i ≤ Δ := by
    intro i
    have hzi_nonneg : 0 ≤ z i := (hz_bounds i).1
    have hzi_le : z i ≤ Δ := (hz_bounds i).2
    have hzPrimitive_nonneg : 0 ≤ zPrimitive i := by
      -- Integer division by a positive gcd preserves nonnegativity.
      exact Int.ediv_nonneg hzi_nonneg (by exact_mod_cast (Nat.zero_le gN))
    have hg_one_le : (1 : ℤ) ≤ gN := by
      exact_mod_cast (Nat.succ_le_of_lt hg_pos)
    have hzPrimitive_le_z : zPrimitive i ≤ z i := by
      -- Since `gN ≥ 1`, the normalized coordinate is bounded by the original coordinate.
      calc
        zPrimitive i ≤ (gN : ℤ) * zPrimitive i := by
          simpa using mul_le_mul_of_nonneg_right hg_one_le hzPrimitive_nonneg
        _ = z i := by
          simpa [zPrimitive] using (Int.mul_ediv_cancel' (hz_dvd i))
    exact ⟨hzPrimitive_nonneg, hzPrimitive_le_z.trans hzi_le⟩
  have hzPrimitive_gcd :
      Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (zPrimitive i)) = 1 := by
    -- Dividing by the coordinate gcd gives a vector with coordinate gcd one.
    simpa [zPrimitive, hgN] using PrimitiveIntegerVector.gcd_ediv_eq_one z hz_ne
  exact ⟨zPrimitive, hsamePrimitive, hzPrimitive_ne, hzPrimitive_bounds, hzPrimitive_gcd⟩

/-- Let `C = {x ∈ ℝ^n | A x = 0, x ≥ 0}` where `A` is an integral matrix. Let `Δ`
be the largest among the absolute values of the determinants of the square submatrices of `A`.
Then the extreme rays of `C` have a finite representative family of integral vectors whose
coordinates all lie in `[-Δ, Δ]`. -/
theorem exists_boundedIntegral_extremeRay_representatives
    (A : Matrix (Fin m) (Fin n) ℤ)
    (Δ : ℤ)
    (hΔ : Matrix.IsLargestAbsSubdeterminant A Δ) :
    ∃ q : ℕ,
      ∃ rays : Fin q → Fin n → ℝ,
        IsExtremeRayRepresentativeFamily
            (LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0) rays ∧
          (∀ t : Fin q, rays t ∈ ℤ^n) ∧
          ∀ t : Fin q, ∀ j : Fin n, (-(Δ : ℝ)) ≤ rays t j ∧ rays t j ≤ (Δ : ℝ) := by
  classical
  let C : Set (Fin n → ℝ) := LinearProgramming.standardEqualityForm (A.map (Int.castRingHom ℝ)) 0
  let box : Set (Fin n → ℤ) := {z | ∀ i : Fin n, z i ∈ Set.Icc 0 Δ}
  let primitiveExtremeBox : Set (Fin n → ℤ) :=
    {z |
      z ≠ 0 ∧
        (∀ i : Fin n, 0 ≤ z i ∧ z i ≤ Δ) ∧
        Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) = 1 ∧
        IsExtremeRayOfCone C (fun i ↦ (z i : ℝ))}
  have hΔ_nonneg : 0 ≤ Δ := Matrix.IsLargestAbsSubdeterminant.nonneg A Δ hΔ
  have hboxFinite : box.Finite := by
    -- The bounded integer coordinate box is finite.
    simpa [box, Set.pi] using
      (Set.Finite.pi' (t := fun i : Fin n ↦ Set.Icc (0 : ℤ) Δ)
        fun i ↦ Set.finite_Icc (0 : ℤ) Δ)
  have hprimitiveExtremeBoxFinite : primitiveExtremeBox.Finite := by
    -- Filtering the box by primitive and extreme-ray conditions preserves finiteness.
    refine hboxFinite.subset ?_
    intro z hz
    exact hz.2.1
  obtain ⟨q, zs, hzs_inj, hzs_range⟩ := hprimitiveExtremeBoxFinite.fin_param
  let rays : Fin q → Fin n → ℝ := fun t i ↦ (zs t i : ℝ)
  refine ⟨q, rays, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t
      -- Each enumerated vector was filtered to be an extreme-ray generator.
      have ht_mem : zs t ∈ primitiveExtremeBox := by
        rw [← hzs_range]
        exact ⟨t, rfl⟩
      exact ht_mem.2.2.2
    · intro s t hst
      intro hsame
      -- Same-ray primitive nonnegative generators must coincide, contradicting injectivity.
      have hs_mem : zs s ∈ primitiveExtremeBox := by
        rw [← hzs_range]
        exact ⟨s, rfl⟩
      have ht_mem : zs t ∈ primitiveExtremeBox := by
        rw [← hzs_range]
        exact ⟨t, rfl⟩
      have hEq :
          zs s = zs t :=
        PrimitiveIntegerVector.eq_of_sameRay_of_nonneg
          hs_mem.1
          ht_mem.1
          (fun i ↦ (hs_mem.2.1 i).1)
          (fun i ↦ (ht_mem.2.1 i).1)
          hs_mem.2.2.1
          ht_mem.2.2.1
          hsame
      exact hst (hzs_inj hEq)
    · intro r hr
      -- Coverage comes from the bounded primitive same-ray generator lemma.
      obtain ⟨z, hsame, hz_ne, hz_bounds, hz_primitive⟩ :=
        exists_boundedPrimitiveGenerator_of_extremeRay A Δ hΔ hr
      have hz_extreme : IsExtremeRayOfCone C (fun i ↦ (z i : ℝ)) := by
        -- Replacing an extreme generator by a nonzero vector on the same ray preserves the ray.
        exact isExtremeRayOfCone_of_sameRay hr hsame (intCastVector_ne_zero hz_ne)
      have hz_mem : z ∈ primitiveExtremeBox :=
        ⟨hz_ne, hz_bounds, hz_primitive, hz_extreme⟩
      rw [← hzs_range] at hz_mem
      rcases hz_mem with ⟨t, rfl⟩
      exact ⟨t, hsame⟩
  · intro t
    -- The enumerated rays are integer vectors by construction.
    exact intCastVector_mem_integerVectors (zs t)
  · intro t j
    -- Nonnegativity and `Δ ≥ 0` convert the `[0, Δ]` bounds into `[-Δ, Δ]`.
    have ht_mem : zs t ∈ primitiveExtremeBox := by
      rw [← hzs_range]
      exact ⟨t, rfl⟩
    constructor
    · have hzj_nonneg_real : (0 : ℝ) ≤ rays t j := by
        simpa [rays] using (show (0 : ℝ) ≤ (zs t j : ℝ) by exact_mod_cast (ht_mem.2.1 j).1)
      have hΔ_nonneg_real : (0 : ℝ) ≤ (Δ : ℝ) := by
        exact_mod_cast hΔ_nonneg
      linarith
    · simpa [rays] using (show (zs t j : ℝ) ≤ (Δ : ℝ) by exact_mod_cast (ht_mem.2.1 j).2)

end LinearProgramming
