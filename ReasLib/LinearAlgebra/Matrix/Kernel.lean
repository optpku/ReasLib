/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import ReasLib.Analysis.Normed.CoordinateDual

/-!
# Kernels of matrices with independent rows

In real dimension `n`, the common kernel of `n - 1` independent rows is
spanned by any nonzero vector it contains. Every row annihilating that
vector lies in the span of the selected rows. The selected rows can attain
arbitrary prescribed values, and those values determine the evaluation
of every row in their span.

A full-row-rank real matrix with one more column than rows has an invertible
square block obtained by deleting one column. For an integer matrix and such
a block, the determinant and Cramer's rule give an explicit nonzero integer
kernel vector.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Sections 3.12 and 3.18.
-/

public section

open scoped Matrix BigOperators

namespace Matrix

variable {m n : ℕ}

/-- If a nonzero vector annihilates `n - 1` selected independent rows in `ℝ^n`, every
vector annihilating those rows belongs to its span. -/
lemma mem_span_singleton_of_selected_rows_zero
    (A : Matrix (Fin m) (Fin n) ℝ)
    {r s : Fin n → ℝ}
    (hr_ne_zero : r ≠ 0)
    (I : Fin (n - 1) ↪ Fin m)
    (hI_active : ∀ i : Fin (n - 1), (A *ᵥ r) (I i) = 0)
    (hI_linearIndependent : LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)))
    (hs_zero : ∀ i : Fin (n - 1), (A *ᵥ s) (I i) = 0) :
    s ∈ Submodule.span ℝ ({r} : Set (Fin n → ℝ)) := by
  have hn_pos : 0 < n := by
    -- A nonzero vector cannot live in the zero-dimensional ambient space.
    by_contra hn
    have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    apply hr_ne_zero
    ext i
    exact Fin.elim0 i
  let B : Matrix (Fin (n - 1)) (Fin n) ℝ := fun i j ↦ A (I i) j
  have hB_rows : LinearIndependent ℝ B.row := by
    -- The selected rows of `A` are exactly the rows of the rectangular selected matrix.
    simpa [B, Matrix.row] using hI_linearIndependent
  have hB_rank : B.rank = n - 1 := by
    -- Full row rank records the independence of the chosen active rows.
    simpa [B] using LinearIndependent.rank_matrix hB_rows
  have hker_finrank : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 1 := by
    calc
      Module.finrank ℝ (LinearMap.ker B.mulVecLin) = n - B.rank := by
        simpa using finrank_matrix_kernel_eq_ambient_sub_rank B
      _ = n - (n - 1) := by rw [hB_rank]
      _ = 1 := by omega
  have hr_ker : r ∈ LinearMap.ker B.mulVecLin := by
    -- The extreme-ray generator satisfies the selected active equations.
    change B *ᵥ r = 0
    ext i
    simpa [B, Matrix.mulVec] using hI_active i
  have hs_ker : s ∈ LinearMap.ker B.mulVecLin := by
    -- The comparison vector satisfies the same selected-row equations.
    change B *ᵥ s = 0
    ext i
    simpa [B, Matrix.mulVec] using hs_zero i
  have hr_sub_ne_zero : (⟨r, hr_ker⟩ : LinearMap.ker B.mulVecLin) ≠ 0 := by
    -- Passing to the kernel subtype does not create a new zero vector.
    intro hzero
    apply hr_ne_zero
    exact congrArg Subtype.val hzero
  obtain ⟨μ, hμ⟩ :=
    exists_smul_eq_of_finrank_eq_one
      (V := LinearMap.ker B.mulVecLin) hker_finrank
      (x := ⟨r, hr_ker⟩) hr_sub_ne_zero ⟨s, hs_ker⟩
  -- Convert the one-dimensional kernel relation back to the ambient space.
  exact Submodule.mem_span_singleton.mpr ⟨μ, by simpa using congrArg Subtype.val hμ⟩

/-- In an `(r × (r + 1))` full-row-rank matrix, one can delete a single
column and keep an invertible square block. -/
lemma exists_isUnit_deleteColumn_of_row_independent
    {r : ℕ}
    (N : Matrix (Fin r) (Fin (r + 1)) ℝ)
    (hrows : LinearIndependent ℝ N.row) :
    ∃ pivot : Fin (r + 1), IsUnit (N.submatrix id (Fin.succAbove pivot)) := by
  classical
  obtain ⟨J, hJunit⟩ := exists_isUnit_column_submatrix_of_row_independent N hrows
  have hJ_cols : LinearIndependent ℝ (fun i : Fin r ↦ N.col (J i)) := by
    -- The invertible selected square block records the chosen independent column family.
    have hsub_cols : LinearIndependent ℝ (N.submatrix id J).col :=
      (linearIndependent_col_iff_isUnit).mpr hJunit
    exact hsub_cols
  have hJ_not_surj : ¬ Function.Surjective J := by
    intro hsurj
    have hcard : r + 1 ≤ r := by
      simpa using Fintype.card_le_of_surjective J hsurj
    omega
  obtain ⟨pivot, hpivot⟩ : ∃ pivot : Fin (r + 1), pivot ∉ Set.range J := by
    by_contra hnone
    apply hJ_not_surj
    intro j
    by_contra hj
    exact hnone ⟨j, hj⟩
  let J' : Fin r → {x : Fin (r + 1) // x ≠ pivot} := fun i ↦ ⟨J i, by
    intro hJi
    exact hpivot ⟨i, hJi⟩⟩
  have hJ'_bijective : Function.Bijective J' := by
    refine (Fintype.bijective_iff_injective_and_card J').mpr ?_
    constructor
    · intro i j hij
      apply J.injective
      exact congrArg Subtype.val hij
    · simp
  let eJ : Fin r ≃ {x : Fin (r + 1) // x ≠ pivot} := Equiv.ofBijective J' hJ'_bijective
  let τ : Fin r ≃ Fin r := (finSuccAboveEquiv pivot).trans eJ.symm
  have hcanonical_cols :
      LinearIndependent ℝ (fun i : Fin r ↦ N.col (pivot.succAbove i)) := by
    -- The canonical deleted-column family is the chosen basis up to a permutation of the indices.
    have hperm :
        (fun i : Fin r ↦ N.col (pivot.succAbove i)) =
          fun i : Fin r ↦ N.col (J (τ i)) := by
      funext i
      have hsub : J' (τ i) = finSuccAboveEquiv pivot i := by
        change J' (eJ.symm (finSuccAboveEquiv pivot i)) = finSuccAboveEquiv pivot i
        exact eJ.apply_symm_apply (finSuccAboveEquiv pivot i)
      have hval : J (τ i) = pivot.succAbove i := by
        change Subtype.val (J' (τ i)) = Subtype.val (finSuccAboveEquiv pivot i)
        exact congrArg Subtype.val hsub
      simpa [hval]
    have hperm_linear : LinearIndependent ℝ (fun i : Fin r ↦ N.col (J (τ i))) := by
      exact hJ_cols.comp τ τ.injective
    exact hperm.symm ▸ hperm_linear
  have hcanonical_sub_cols : LinearIndependent ℝ (N.submatrix id (Fin.succAbove pivot)).col := by
    -- Repackage the canonical deleted columns as the column family of the square submatrix.
    exact hcanonical_cols
  exact ⟨pivot, (linearIndependent_col_iff_isUnit).1 hcanonical_sub_cols⟩

/-- Inserting the pivot coordinate splits a row dot product into the
pivot term and the remaining `succAbove` coordinates. -/
private lemma rowDot_insertNth
    {r : ℕ}
    (pivot : Fin (r + 1))
    (row : Fin (r + 1) → ℤ)
    (xPivot : ℤ)
    (xRest : Fin r → ℤ) :
    dotProduct row (Fin.insertNth pivot xPivot xRest) =
      row pivot * xPivot + ∑ i : Fin r, row (pivot.succAbove i) * xRest i := by
  -- Split the full sum into the pivot contribution and the remaining `succAbove` coordinates.
  let z : Fin (r + 1) → ℤ := Fin.insertNth pivot xPivot xRest
  simpa [dotProduct, z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
    (Fin.sum_univ_succAbove (fun i : Fin (r + 1) ↦ row i * z i) pivot)

/-- Once a deleted square block is nonsingular, the deleted-column
Cramer construction gives a nonzero kernel vector for the original rectangular matrix. -/
lemma deletedColumnCramerKernelWitness
    {r : ℕ}
    (M : Matrix (Fin r) (Fin (r + 1)) ℤ)
    (pivot : Fin (r + 1))
    (hdet_ne_zero : (M.submatrix id (Fin.succAbove pivot)).det ≠ 0) :
    let B : Matrix (Fin r) (Fin r) ℤ := M.submatrix id (Fin.succAbove pivot)
    let rhs : Fin r → ℤ := fun i ↦ M i pivot
    let z : Fin (r + 1) → ℤ := Fin.insertNth pivot B.det (fun i ↦ -(B.cramer rhs i))
    z ≠ 0 ∧ M *ᵥ z = 0 := by
  let B : Matrix (Fin r) (Fin r) ℤ := M.submatrix id (Fin.succAbove pivot)
  let rhs : Fin r → ℤ := fun i ↦ M i pivot
  let z : Fin (r + 1) → ℤ := Fin.insertNth pivot B.det (fun i ↦ -(B.cramer rhs i))
  refine ⟨?_, ?_⟩
  · -- The inserted pivot coordinate is the nonzero determinant of the deleted square block.
    intro hz
    apply hdet_ne_zero
    have hzPivot : z pivot = 0 := by
      simpa [z] using congrFun hz pivot
    simpa [z, Fin.insertNth_apply_same] using hzPivot
  · -- The rectangular Cramer vector is designed so the deleted block contribution cancels the pivot.
    ext i
    have hmul_neg :
        B *ᵥ (fun s : Fin r ↦ -(B.cramer rhs s)) =
          -(B *ᵥ B.cramer rhs) := by
      exact Matrix.mulVec_neg (B.cramer rhs) B
    have hrow_neg :
        ∑ s : Fin r, B i s * (-(B.cramer rhs s)) = -(B.det * rhs i) := by
      have hAt : (B *ᵥ (fun s : Fin r ↦ -(B.cramer rhs s))) i = (-(B.det • rhs)) i := by
        calc
          (B *ᵥ (fun s : Fin r ↦ -(B.cramer rhs s))) i
              = (-(B *ᵥ B.cramer rhs)) i := by
                  simpa using congrFun hmul_neg i
          _ = (-(B.det • rhs)) i := by
                simpa using congrArg Neg.neg (congrFun (Matrix.mulVec_cramer B rhs) i)
      simpa [Matrix.mulVec, dotProduct, rhs] using hAt
    -- Split the full row sum at the deleted pivot coordinate and rewrite the remaining block part
    -- through Cramer's rule on `B`.
    calc
      (M *ᵥ z) i = M i pivot * B.det + ∑ s : Fin r, M i (pivot.succAbove s) * (-(B.cramer rhs s)) := by
        simp [Matrix.mulVec, z, rowDot_insertNth, B]
      _ = rhs i * B.det + ∑ s : Fin r, B i s * (-(B.cramer rhs s)) := by
        simp [B, rhs]
      _ = rhs i * B.det + (-(B.det * rhs i)) := by rw [hrow_neg]
      _ = 0 := by ring

/-- Linearly independent selected rows can attain any prescribed values `b (I i)`
simultaneously at a vector in the domain of the matrix. -/
lemma exists_mulVec_eq_on_independent_rows
    {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Fin k ↪ Fin m)
    (hI_linearIndependent : LinearIndependent ℝ (fun i : Fin k ↦ A (I i))) :
    ∃ x0 : Fin n → ℝ, ∀ i : Fin k, (A *ᵥ x0) (I i) = b (I i) := by
  let S : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (Set.range fun i : Fin k ↦ A (I i))
  let coeffValue : (Fin k →₀ ℝ) →ₗ[ℝ] ℝ :=
    Finsupp.lsum ℝ fun i : Fin k ↦ LinearMap.id.smulRight (b (I i))
  let ψ : S →ₗ[ℝ] ℝ :=
    coeffValue.comp (LinearIndependent.repr hI_linearIndependent)
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ψ.comp (S.projectionOnto T hST)
  let x0 : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm φ
  refine ⟨x0, ?_⟩
  intro i
  have hphi : (dotProductEquiv ℝ (Fin n)) x0 = φ := by
    simp [x0]
  have hrow_mem : A (I i) ∈ S := by
    exact Submodule.subset_span ⟨i, rfl⟩
  have hproj :
      S.projectionOnto T hST (A (I i)) = ⟨A (I i), hrow_mem⟩ := by
    -- Projecting a selected row back onto its own span does not change it.
    simpa using S.projectionOnto_apply_left hST ⟨A (I i), hrow_mem⟩
  have hrepr :
      LinearIndependent.repr hI_linearIndependent ⟨A (I i), hrow_mem⟩ = Finsupp.single i 1 := by
    apply LinearIndependent.repr_eq_single
    rfl
  -- Evaluate the extended linear functional on each selected row and convert back through
  -- `dotProductEquiv`.
  calc
    (A *ᵥ x0) (I i) = A (I i) ⬝ᵥ x0 := by
      simp [Matrix.mulVec]
    _ = x0 ⬝ᵥ A (I i) := by
          rw [dotProduct_comm]
    _ = φ (A (I i)) := by
          simpa using
            congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ ↦ f (A (I i))) hphi
    _ = ψ ⟨A (I i), hrow_mem⟩ := by
          simp [φ, hproj]
    _ = coeffValue (Finsupp.single i 1) := by
          simp [ψ, hrepr]
    _ = b (I i) := by
          simp [coeffValue]

/-- Every zero-slope row lies in the span of the selected active
independent rows. -/
lemma row_mem_span_of_selected_rows_annihilate
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {r : Fin n → ℝ}
    (hr_ne_zero : r ≠ 0)
    (I : Fin (n - 1) ↪ Fin m)
    (hI_active : ∀ i : Fin (n - 1), (A *ᵥ r) (I i) = 0)
    (hI_linearIndependent : LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)))
    {j : Fin m}
    (hj_zero : (A *ᵥ r) j = 0) :
    A j ∈ Submodule.span ℝ (Set.range fun i : Fin (n - 1) ↦ A (I i)) := by
  let S : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (Set.range fun i : Fin (n - 1) ↦ A (I i))
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductStrongDual r).toLinearMap
  have hS_le : S ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    -- Each selected row annihilates `r`, so the entire span sits in the orthogonal hyperplane.
    change L (A (I i)) = 0
    change dotProductStrongDual r (A (I i)) = 0
    rw [dotProductStrongDual_apply, dotProduct_comm]
    simpa [Matrix.mulVec] using hI_active i
  have hL_ne : L ≠ 0 := by
    obtain ⟨k, hk_nonzero⟩ := Function.ne_iff.mp hr_ne_zero
    intro hL_zero
    have hk_eval : L (Pi.single k 1) = 0 := by
      simpa [hL_zero]
    have : r k = 0 := by
      simpa [L, dotProductStrongDual_apply, dotProduct, Pi.single_apply] using hk_eval
    exact hk_nonzero this
  have hS_finrank : Module.finrank ℝ S = n - 1 := by
    simpa [S] using finrank_span_eq_card (R := ℝ) (b := fun i : Fin (n - 1) ↦ A (I i))
      hI_linearIndependent
  have hker_finrank : Module.finrank ℝ (LinearMap.ker L) = n - 1 := by
    have hker_add_one :
        Module.finrank ℝ (LinearMap.ker L) + 1 = n := by
      simpa [L, Module.finrank_fintype_fun_eq_card] using
        Module.Dual.finrank_ker_add_one_of_ne_zero (f := L) hL_ne
    omega
  have hS_eq : S = LinearMap.ker L := by
    exact Submodule.eq_of_le_of_finrank_eq hS_le (hS_finrank.trans hker_finrank.symm)
  have hj_mem_ker : A j ∈ LinearMap.ker L := by
    -- The target row also annihilates `r`, so it belongs to the same hyperplane.
    change L (A j) = 0
    change dotProductStrongDual r (A j) = 0
    rw [dotProductStrongDual_apply, dotProduct_comm]
    simpa [Matrix.mulVec] using hj_zero
  change A j ∈ S
  exact hS_eq.symm ▸ hj_mem_ker

/-- A zero-slope row is a linear combination of the selected active
independent rows. -/
private lemma exists_row_eq_sum_of_selected_rows_annihilate
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {r : Fin n → ℝ}
    (hr_ne_zero : r ≠ 0)
    (I : Fin (n - 1) ↪ Fin m)
    (hI_active : ∀ i : Fin (n - 1), (A *ᵥ r) (I i) = 0)
    (hI_linearIndependent : LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)))
    {j : Fin m}
    (hj_zero : (A *ᵥ r) j = 0) :
    ∃ coeff : Fin (n - 1) → ℝ, A j = ∑ i : Fin (n - 1), coeff i • A (I i) := by
  have hj_mem :
      A j ∈ Submodule.span ℝ (Set.range fun i : Fin (n - 1) ↦ A (I i)) :=
    row_mem_span_of_selected_rows_annihilate A hr_ne_zero I hI_active hI_linearIndependent hj_zero
  rw [Submodule.mem_span_range_iff_exists_fun] at hj_mem
  rcases hj_mem with ⟨coeff, hcoeff⟩
  exact ⟨coeff, hcoeff.symm⟩

/-- If two vectors satisfy the same equalities on `n - 1` independent rows annihilating
`r ≠ 0`, their row evaluations agree on every row annihilating `r`. -/
lemma mulVec_eq_of_selected_row_equalities
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {r x y : Fin n → ℝ}
    {b : Fin m → ℝ}
    (hr_ne_zero : r ≠ 0)
    (I : Fin (n - 1) ↪ Fin m)
    (hI_active : ∀ i : Fin (n - 1), (A *ᵥ r) (I i) = 0)
    (hI_linearIndependent : LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)))
    (hx_eq : ∀ i : Fin (n - 1), (A *ᵥ x) (I i) = b (I i))
    (hy_eq : ∀ i : Fin (n - 1), (A *ᵥ y) (I i) = b (I i))
    {j : Fin m}
    (hj_zero : (A *ᵥ r) j = 0) :
    (A *ᵥ x) j = (A *ᵥ y) j := by
  obtain ⟨coeff, hrow⟩ :=
    exists_row_eq_sum_of_selected_rows_annihilate A hr_ne_zero I hI_active hI_linearIndependent hj_zero
  -- Rewrite the zero-slope row through the selected basis at `x`.
  have hx_row_eval :
      (A *ᵥ x) j = ∑ i : Fin (n - 1), coeff i * b (I i) := by
    calc
      (A *ᵥ x) j = A j ⬝ᵥ x := by
        simp [Matrix.mulVec]
      _ = (∑ i : Fin (n - 1), coeff i • A (I i)) ⬝ᵥ x := by
        rw [hrow]
      _ = ∑ i : Fin (n - 1), coeff i * (A (I i) ⬝ᵥ x) := by
        rw [sum_dotProduct]
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_dotProduct]
        simp [smul_eq_mul]
      _ = ∑ i : Fin (n - 1), coeff i * b (I i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdot : A (I i) ⬝ᵥ x = (A *ᵥ x) (I i) := by
          simp [Matrix.mulVec]
        rw [hdot, hx_eq i]
  -- The same selected-row coordinates give the same row value at `y`.
  have hy_row_eval :
      (A *ᵥ y) j = ∑ i : Fin (n - 1), coeff i * b (I i) := by
    calc
      (A *ᵥ y) j = A j ⬝ᵥ y := by
        simp [Matrix.mulVec]
      _ = (∑ i : Fin (n - 1), coeff i • A (I i)) ⬝ᵥ y := by
        rw [hrow]
      _ = ∑ i : Fin (n - 1), coeff i * (A (I i) ⬝ᵥ y) := by
        rw [sum_dotProduct]
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_dotProduct]
        simp [smul_eq_mul]
      _ = ∑ i : Fin (n - 1), coeff i * b (I i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdot : A (I i) ⬝ᵥ y = (A *ᵥ y) (I i) := by
          simp [Matrix.mulVec]
        rw [hdot, hy_eq i]
  rw [hx_row_eval, hy_row_eval]

end Matrix
