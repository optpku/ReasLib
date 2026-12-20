/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import ReasLib.Analysis.Matrix.GramSchmidt
public import ReasLib.LinearAlgebra.Matrix.RationalBasis
public import ReasLib.LinearAlgebra.Matrix.Swap
public import ReasLib.Optimization.IntegerProgramming.BasisReduction
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Lovász reduction of rational lattice bases

Unimodular integer shears size-reduce a rational basis, bounding its
Gram–Schmidt coefficients by one half in absolute value. The proof uses a
natural-number potential built from leading Gram determinants after clearing
denominators. Size reduction preserves the potential, and swapping an
adjacent pair that violates the Lovász condition strictly decreases it.
A basis minimizing the potential can therefore be made reduced while
generating the same integer lattice.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.1.1.
-/

@[expose] public section

open InnerProductSpace Module
open ReasLib.Optimization.IntegerProgramming.BasisReduction
open scoped BigOperators Matrix

noncomputable section

/-- The rational Gram matrix of
the original coordinate columns. -/
def RationalBasis.rationalGramMatrix {n : ℕ} (B : RationalBasis n) :
    Matrix (Fin n) (Fin n) ℚ :=
  B.basisMatrixᵀ * B.basisMatrix

/-- The rational Gram matrix
after an integral change of columns. -/
def RationalBasis.changedRationalGram {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  (U.map (Int.castRingHom ℚ))ᵀ * B.rationalGramMatrix * U.map (Int.castRingHom ℚ)

/-- The fixed-denominator
integral Gram matrix transported by an integral column change. -/
def RationalBasis.integralGramMatrix {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Uᵀ * B.rationalGramMatrix.num * U

/-- The determinant of a leading
principal block of the fixed-denominator integral Gram matrix. -/
def RationalBasis.prefixGramDet {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : ℤ :=
  ((B.integralGramMatrix U).submatrix
    ((↑) : Set.Iic j → Fin n) ((↑) : Set.Iic j → Fin n)).det

/-- The natural-valued sum of
the absolute leading integral Gram determinants. -/
def RationalBasis.prefixGramPotential {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  ∑ j, (B.prefixGramDet U j).natAbs

/-- Casting the numerator of a
rational matrix recovers its fixed denominator times the original matrix. -/
private lemma Matrix.num_map_ratCast_eq_den_smul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) :
    A.num.map (Int.castRingHom ℚ) = (A.den : ℚ) • A := by
  -- Clear the nonzero common denominator entrywise using `Matrix.num_div_den`.
  ext i j
  have hden : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
  have hentry := (div_eq_iff hden).mp (A.num_div_den i j)
  simpa [Matrix.map_apply, smul_apply, mul_comm] using hentry

/-- The transported integral
Gram matrix casts to the fixed denominator times the transported rational Gram matrix. -/
lemma RationalBasis.integralGramMatrix_map_ratCast {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) :
    (B.integralGramMatrix U).map (Int.castRingHom ℚ) =
      (B.rationalGramMatrix.den : ℚ) • B.changedRationalGram U := by
  -- Move the cast through both products and use the numerator/denominator identity once.
  rw [RationalBasis.integralGramMatrix, RationalBasis.changedRationalGram,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    Matrix.num_map_ratCast_eq_den_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Right multiplication by an
off-diagonal integral transvection preserves unit determinant. -/
lemma RationalBasis.mulTransvection_isUnit_det {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k ≠ j) (q : ℤ) :
    IsUnit (U * Matrix.transvection k j q).det := by
  -- The transvection has determinant one, so the product retains the original determinant.
  rw [Matrix.det_mul, Matrix.det_transvection_of_ne k j hkj q, mul_one]
  exact hU

/-- Casting an integral column
transvection commutes with the rational basis-matrix change. -/
private lemma RationalBasis.changedMatrix_mulTransvection {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (k j : Fin n) (q : ℤ) :
    ((B.basisMatrix *
          (U * Matrix.transvection k j q).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) =
      ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *
        Matrix.transvection k j (q : ℝ) := by
  -- Move both scalar casts through multiplication and identify the cast transvection entrywise.
  have hCastU :
      (U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        U.map (Int.castRingHom ℝ) := by
    ext a b
    simp only [Matrix.map_apply]
    exact_mod_cast rfl
  have hCastT :
      ((Matrix.transvection k j q).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        Matrix.transvection k j (q : ℝ) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.single_apply, Matrix.one_apply]
    split_ifs
    all_goals norm_num
  calc
    ((B.basisMatrix *
          (U * Matrix.transvection k j q).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) =
        B.basisMatrix.map (Rat.castHom ℝ) *
          ((U * Matrix.transvection k j q).map (Int.castRingHom ℚ)).map
            (Rat.castHom ℝ) := by
      rw [Matrix.map_mul]
    _ = B.basisMatrix.map (Rat.castHom ℝ) *
          (U.map (Int.castRingHom ℝ) * Matrix.transvection k j (q : ℝ)) := by
      rw [Matrix.map_mul, Matrix.map_mul, hCastU, hCastT]
    _ = (B.basisMatrix.map (Rat.castHom ℝ) * U.map (Int.castRingHom ℝ)) *
          Matrix.transvection k j (q : ℝ) := by
      rw [Matrix.mul_assoc]
    _ = ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *
          Matrix.transvection k j (q : ℝ) := by
      rw [Matrix.map_mul, hCastU]

/-- An integral right
transvection adds the indicated earlier basis multiple to exactly one basis vector. -/
lemma RationalBasis.basisAfterUnimodular_mulTransvection_apply {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k ≠ j) (q : ℤ) (l : Fin n) :
    B.basisAfterUnimodular (U * Matrix.transvection k j q)
        (RationalBasis.mulTransvection_isUnit_det U hU hkj q) l =
      if l = j then
        B.basisAfterUnimodular U hU l +
          (q : ℝ) • B.basisAfterUnimodular U hU k
      else B.basisAfterUnimodular U hU l := by
  -- Rewrite both bases as matrix columns, then use the two transvection column formulas.
  rw [B.basisAfterUnimodular_apply]
  rw [B.changedMatrix_mulTransvection]
  by_cases hl : l = j
  · subst l
    rw [ite_eq_left rfl, B.basisAfterUnimodular_apply, B.basisAfterUnimodular_apply]
    ext i
    simp [Matrix.col_apply, Matrix.mul_transvection_apply_same]
  · rw [ite_eq_right hl, B.basisAfterUnimodular_apply]
    ext i
    simp [Matrix.col_apply, Matrix.mul_transvection_apply_of_ne, hl]

/-- At the changed column, the
difference produced by a negative transvection is the corresponding negative scalar multiple. -/
private lemma RationalBasis.basisAfterUnimodular_mulTransvection_sub_apply_same {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k ≠ j) (q : ℤ) :
    B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU hkj (-q)) j -
        B.basisAfterUnimodular U hU j =
      (-q : ℝ) • B.basisAfterUnimodular U hU k := by
  -- Specialize the column-update formula and cancel the unchanged column.
  rw [B.basisAfterUnimodular_mulTransvection_apply U hU hkj (-q) j,
    ite_eq_left rfl, add_sub_cancel_left]
  simp

/-- Away from the changed
column, a transvection produces zero basis-vector difference. -/
private lemma RationalBasis.basisAfterUnimodular_mulTransvection_sub_apply_of_ne {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k ≠ j) (q : ℤ) (l : Fin n) (hl : l ≠ j) :
    B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU hkj (-q)) l -
        B.basisAfterUnimodular U hU l = 0 := by
  -- Specialize the unchanged-column branch and subtract the common vector.
  rw [B.basisAfterUnimodular_mulTransvection_apply U hU hkj (-q) l,
    ite_eq_right hl, sub_self]

/-- The changed vector under a
negative column transvection is the old vector minus the selected integral multiple. -/
private lemma RationalBasis.basisAfterUnimodular_mulTransvection_apply_same_sub {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k ≠ j) (q : ℤ) :
    B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
        (RationalBasis.mulTransvection_isUnit_det U hU hkj (-q)) j =
      B.basisAfterUnimodular U hU j -
        (q : ℝ) • B.basisAfterUnimodular U hU k := by
  -- Specialize the update formula and normalize the cast of the negative integer coefficient.
  rw [B.basisAfterUnimodular_mulTransvection_apply U hU hkj (-q) j, ite_eq_left rfl]
  simp [sub_eq_add_neg]

/-- Subtracting an integral
multiple of an earlier column is a lower-triangular basis update. -/
lemma RationalBasis.basisAfterUnimodular_mulTransvection_lowerTriangular {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k < j) (q : ℤ) :
    ∀ l,
      B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU (ne_of_lt hkj) (-q)) l -
        B.basisAfterUnimodular U hU l ∈
      Submodule.span ℝ (B.basisAfterUnimodular U hU '' Set.Iio l) := by
  -- The changed column is an earlier-generator multiple, while every other difference is zero.
  intro l
  by_cases hl : l = j
  · subst l
    rw [B.basisAfterUnimodular_mulTransvection_sub_apply_same U hU (ne_of_lt hkj) q]
    have hgen :
        B.basisAfterUnimodular U hU k ∈
          Submodule.span ℝ (B.basisAfterUnimodular U hU '' Set.Iio j) :=
      Submodule.subset_span ⟨k, hkj, rfl⟩
    exact Submodule.smul_mem _ (-q : ℝ) hgen
  · rw [B.basisAfterUnimodular_mulTransvection_sub_apply_of_ne U hU (ne_of_lt hkj) q l hl]
    exact Submodule.zero_mem _

/-- Subtracting an integral
multiple of an earlier column preserves the complete Gram-Schmidt basis. -/
lemma RationalBasis.basisAfterUnimodular_mulTransvection_gramSchmidtBasis {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k < j) (q : ℤ) :
    gramSchmidtBasis (B.basisAfterUnimodular U hU) =
      gramSchmidtBasis
        (B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU (ne_of_lt hkj) (-q))) := by
  -- Feed the separately certified lower-triangular update into Gram-Schmidt invariance.
  exact ReasLib.GramSchmidt.basisReductionStepOnePreservesGramSchmidtBasis _ _
    (B.basisAfterUnimodular_mulTransvection_lowerTriangular U hU hkj q)

/-- An earlier-column shear
subtracts its integral coefficient from the corresponding Gram-Schmidt coefficient. -/
lemma RationalBasis.basisAfterUnimodular_mulTransvection_coefficient {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k < j) (q : ℤ) :
    gram_schmidt_coefficient
        (B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU (ne_of_lt hkj) (-q))) j k =
      gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k - (q : ℝ) := by
  -- Combine Gram-Schmidt invariance with the explicit changed-vector formula.
  exact ReasLib.Optimization.IntegerProgramming.BasisReduction.coefficient_sub_smul_self _ _ j k (q : ℝ)
    (B.basisAfterUnimodular_mulTransvection_gramSchmidtBasis U hU hkj q)
    (B.basisAfterUnimodular_mulTransvection_apply_same_sub U hU (ne_of_lt hkj) q)

/-- An earlier-column shear
leaves every coefficient indexed strictly after the source column unchanged. -/
lemma RationalBasis.basisAfterUnimodular_mulTransvection_coefficient_of_lt {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j l : Fin n} (hkj : k < j) (hkl : k < l) (q : ℤ) :
    gram_schmidt_coefficient
        (B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU (ne_of_lt hkj) (-q))) j l =
      gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j l := by
  -- Apply the abstract coefficient invariance to the verified shear interfaces.
  exact ReasLib.Optimization.IntegerProgramming.BasisReduction.coefficient_sub_smul_of_lt _ _ j k l (q : ℝ) hkl
    (B.basisAfterUnimodular_mulTransvection_gramSchmidtBasis U hU hkj q)
    (B.basisAfterUnimodular_mulTransvection_apply_same_sub U hU (ne_of_lt hkj) q)

/-- Choosing the nearest integer
for an earlier-column shear makes the selected Gram-Schmidt coefficient at most `1 / 2`. -/
lemma RationalBasis.basisAfterUnimodular_roundTransvection_coefficient_bound {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {k j : Fin n} (hkj : k < j) :
    let q : ℤ := round (gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k)
    |gram_schmidt_coefficient
        (B.basisAfterUnimodular (U * Matrix.transvection k j (-q))
          (RationalBasis.mulTransvection_isUnit_det U hU (ne_of_lt hkj) (-q))) j k| ≤
      (1 : ℝ) / 2 := by
  -- The coefficient update is exactly the nearest-integer remainder.
  dsimp
  rw [B.basisAfterUnimodular_mulTransvection_coefficient U hU hkj]
  exact abs_sub_round _

/-- A reverse sweep through a
fixed column size-reduces the requested terminal interval while preserving all other columns and
the complete Gram-Schmidt basis. -/
lemma RationalBasis.exists_columnSizeReducedUnimodularForSteps {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    (j : Fin n) (steps : ℕ) (hsteps : steps ≤ j.val) :
    ∃ (U' : Matrix (Fin n) (Fin n) ℤ) (hU' : IsUnit U'.det),
      gramSchmidtBasis (B.basisAfterUnimodular U hU) =
          gramSchmidtBasis (B.basisAfterUnimodular U' hU') ∧
        (∀ l, l ≠ j →
          B.basisAfterUnimodular U' hU' l = B.basisAfterUnimodular U hU l) ∧
        ∀ k, j.val - steps ≤ k.val → k < j →
          |gram_schmidt_coefficient (B.basisAfterUnimodular U' hU') j k| ≤
            (1 : ℝ) / 2 := by
  -- Induct on the number of already processed indices, adding the next shear on the left.
  induction steps generalizing U with
  | zero =>
      refine ⟨U, hU, rfl, ?_, ?_⟩
      · intro l hl
        rfl
      · intro k hinterval hkj
        omega
  | succ steps ih =>
      have hprevious : steps ≤ j.val := by omega
      obtain ⟨U₁, hU₁, hgs₁, hcols₁, hbounds₁⟩ := ih U hU hprevious
      let k : Fin n := ⟨j.val - (steps + 1), by omega⟩
      have hkj : k < j := by
        apply Fin.mk_lt_mk.mpr
        omega
      let q : ℤ := round
        (gram_schmidt_coefficient (B.basisAfterUnimodular U₁ hU₁) j k)
      let U₂ : Matrix (Fin n) (Fin n) ℤ := U₁ * Matrix.transvection k j (-q)
      have hU₂ : IsUnit U₂.det := by
        exact RationalBasis.mulTransvection_isUnit_det U₁ hU₁ (ne_of_lt hkj) (-q)
      refine ⟨U₂, hU₂, ?_, ?_, ?_⟩
      · -- The new shear is lower triangular, so concatenate the two Gram-Schmidt equalities.
        exact hgs₁.trans
          (B.basisAfterUnimodular_mulTransvection_gramSchmidtBasis U₁ hU₁ hkj q)
      · -- Only column `j` changes in either the previous sweep or the new shear.
        intro l hlj
        calc
          B.basisAfterUnimodular U₂ hU₂ l =
              B.basisAfterUnimodular U₁ hU₁ l := by
            dsimp [U₂, hU₂]
            rw [B.basisAfterUnimodular_mulTransvection_apply U₁ hU₁
              (ne_of_lt hkj) (-q) l, ite_eq_right hlj]
          _ = B.basisAfterUnimodular U hU l := hcols₁ l hlj
      · -- The new endpoint is bounded by rounding; later processed indices retain their bounds.
        intro l hinterval hlj
        by_cases hlk : l = k
        · subst l
          dsimp [U₂, hU₂, q]
          exact B.basisAfterUnimodular_roundTransvection_coefficient_bound U₁ hU₁ hkj
        · have hkl : k < l := by
            have hkle : k.val ≤ l.val := by
              simpa [k] using hinterval
            have hkne : k.val ≠ l.val := by
              intro hval
              apply hlk
              exact Fin.ext hval.symm
            exact Fin.mk_lt_mk.mpr (lt_of_le_of_ne hkle hkne)
          have hpreviousInterval : j.val - steps ≤ l.val := by
            have hklval : k.val < l.val := hkl
            simp only [k] at hklval
            omega
          dsimp [U₂, hU₂, q]
          rw [B.basisAfterUnimodular_mulTransvection_coefficient_of_lt U₁ hU₁ hkj hkl]
          exact hbounds₁ l hpreviousInterval hlj

/-- Every unimodular
representative can be size-reduced by lower-triangular integral shears without changing its
Gram-Schmidt basis. -/
lemma RationalBasis.exists_sizeReducedUnimodular {n : ℕ}
    (B : RationalBasis n) (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) :
    ∃ (U' : Matrix (Fin n) (Fin n) ℤ) (hU' : IsUnit U'.det),
      gramSchmidtBasis (B.basisAfterUnimodular U hU) =
          gramSchmidtBasis (B.basisAfterUnimodular U' hU') ∧
        basis_reduction_condition_i (B.basisAfterUnimodular U' hU') := by
  -- Sweep columns from left to right while retaining the bounds on every completed column.
  have hsweep : ∀ m : ℕ, m ≤ n →
      ∃ (U' : Matrix (Fin n) (Fin n) ℤ) (hU' : IsUnit U'.det),
        gramSchmidtBasis (B.basisAfterUnimodular U hU) =
            gramSchmidtBasis (B.basisAfterUnimodular U' hU') ∧
          ∀ j : Fin n, j.val < m → ∀ k, k < j →
            |gram_schmidt_coefficient (B.basisAfterUnimodular U' hU') j k| ≤
              (1 : ℝ) / 2 := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨U, hU, rfl, ?_⟩
        intro j hj
        omega
    | succ m ih =>
        have hmn : m ≤ n := by omega
        obtain ⟨U₁, hU₁, hgs₁, hbounds₁⟩ := ih hmn
        by_cases hmn' : m < n
        · let j : Fin n := ⟨m, hmn'⟩
          obtain ⟨U₂, hU₂, hgs₂, hcols₂, hbounds₂⟩ :=
            B.exists_columnSizeReducedUnimodularForSteps U₁ hU₁ j j.val (le_refl j.val)
          refine ⟨U₂, hU₂, hgs₁.trans hgs₂, ?_⟩
          intro l hl k hkl
          by_cases hlj : l = j
          · subst l
            exact hbounds₂ k (by simp) hkl
          · have hlm : l.val < m := by
              have hlval_ne : l.val ≠ m := by
                intro hval
                apply hlj
                exact Fin.ext (by simpa [j] using hval)
              omega
            have hvec := hcols₂ l hlj
            have hcoeff :=
              ReasLib.Optimization.IntegerProgramming.BasisReduction.coefficient_eq_of_apply_eq_of_gramSchmidtBasis_eq
                (B.basisAfterUnimodular U₁ hU₁)
                (B.basisAfterUnimodular U₂ hU₂) l k hvec hgs₂
            rw [hcoeff]
            exact hbounds₁ l hlm k hkl
        · have hmnEq : m = n := by omega
          subst m
          omega
  obtain ⟨U', hU', hgs, hbounds⟩ := hsweep n (le_refl n)
  refine ⟨U', hU', hgs, ?_⟩
  -- At the completed sweep, every finite target index lies in the processed range.
  intro j k hkj
  exact hbounds j j.isLt k hkj

/-- Swapping columns in the
unimodular matrix swaps the corresponding vectors of the changed Euclidean basis. -/
lemma RationalBasis.basisAfterUnimodular_mulSwap_apply {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (i j k : Fin n) :
    B.basisAfterUnimodular (U * Matrix.swap ℤ i j)
        (Matrix.isUnit_det_mul_swap U hU i j) k =
      B.basisAfterUnimodular U hU (Equiv.swap i j k) := by
  -- Cast the swapped coordinate matrix and evaluate its requested column.
  have hInt :
      (U * Matrix.swap ℤ i j).map (Int.castRingHom ℚ) =
        U.map (Int.castRingHom ℚ) * Matrix.swap ℚ i j := by
    rw [Matrix.map_mul, Matrix.map_swap]
  have hmatrix :
      (B.basisMatrix * (U * Matrix.swap ℤ i j).map (Int.castRingHom ℚ)).map
          (Rat.castHom ℝ) =
        (B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) *
          Matrix.swap ℝ i j := by
    calc
      (B.basisMatrix * (U * Matrix.swap ℤ i j).map (Int.castRingHom ℚ)).map
          (Rat.castHom ℝ) =
          (B.basisMatrix *
            (U.map (Int.castRingHom ℚ) * Matrix.swap ℚ i j)).map (Rat.castHom ℝ) := by
        rw [hInt]
      _ = ((B.basisMatrix * U.map (Int.castRingHom ℚ)) *
            Matrix.swap ℚ i j).map (Rat.castHom ℝ) := by
        rw [Matrix.mul_assoc]
      _ = (B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) *
            Matrix.swap ℝ i j := by
        rw [Matrix.map_mul, Matrix.map_swap]
  rw [B.basisAfterUnimodular_apply, B.basisAfterUnimodular_apply]
  ext a
  simp only [Matrix.col_apply, hmatrix]
  exact Matrix.mul_swap_apply_equiv
    ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) i j k a

/-- The fixed-denominator Gram
matrix of a column-swapped representative is conjugated by the same swap matrix. -/
lemma RationalBasis.integralGramMatrix_mulSwap {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    B.integralGramMatrix (U * Matrix.swap ℤ i j) =
      Matrix.swap ℤ i j * B.integralGramMatrix U * Matrix.swap ℤ i j := by
  -- Transpose the product, use symmetry of the swap, and reassociate the four factors.
  simp only [RationalBasis.integralGramMatrix, Matrix.transpose_mul, Matrix.transpose_swap]
  noncomm_ring

/-- After swapping adjacent
columns, the new Gram–Schmidt vector at the lower index is the old two-term Lovász vector. -/
lemma RationalBasis.gramSchmidt_mulSwap_current {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (k j : Fin n)
    (hAdjacent : j.val = k.val + 1) :
    gramSchmidt ℝ
        (B.basisAfterUnimodular (U * Matrix.swap ℤ k j)
          (Matrix.isUnit_det_mul_swap U hU k j)) k =
      gramSchmidt ℝ (B.basisAfterUnimodular U hU) j +
        gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k •
          gramSchmidt ℝ (B.basisAfterUnimodular U hU) k := by
  -- Name the old and swapped bases, then identify all vectors strictly before the swap.
  let C := B.basisAfterUnimodular U hU
  let D := B.basisAfterUnimodular (U * Matrix.swap ℤ k j)
    (Matrix.isUnit_det_mul_swap U hU k j)
  have hkj : k ≠ j := by
    intro h
    subst j
    omega
  have hDapply (l : Fin n) : D l = C (Equiv.swap k j l) := by
    exact B.basisAfterUnimodular_mulSwap_apply U hU k j l
  have hprior (l : Fin n) (hlk : l < k) : D l = C l := by
    rw [hDapply, Equiv.swap_apply_of_ne_of_ne]
    · exact ne_of_lt hlk
    · intro hlj
      subst l
      omega
  have hgsPrior (l : Fin n) (hlk : l < k) :
      gramSchmidt ℝ D l = gramSchmidt ℝ C l := by
    apply ReasLib.GramSchmidt.gramSchmidt_eq_of_eqOn_Iic D C l
    intro a hal
    exact hprior a (hal.trans_lt hlk)
  have hDk : D k = C j := by
    rw [hDapply, Equiv.swap_apply_left]
  -- The predecessor sums agree because every earlier vector and Gram–Schmidt vector agrees.
  have hsum :
      ∑ l ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ D l).starProjection (D k) =
        ∑ l ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ C l).starProjection (C j) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hgsPrior l (Finset.mem_Iio.mp hl), hDk]
  have hIio : Finset.Iio j = insert k (Finset.Iio k) := by
    ext l
    simp only [Finset.mem_Iio, Finset.mem_insert]
    constructor
    · intro hlj
      by_cases hlk : l = k
      · exact Or.inl hlk
      · exact Or.inr (by omega)
    · rintro (rfl | hlk)
      · omega
      · omega
  have hknot : k ∉ Finset.Iio k := by
    simp
  have hdecomp := gramSchmidt_def'' ℝ C j
  rw [hIio, Finset.sum_insert hknot] at hdecomp
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdecomp
  have hterm :
      (⟪gramSchmidt ℝ C k, C j⟫_ℝ / ‖gramSchmidt ℝ C k‖ ^ 2) •
          gramSchmidt ℝ C k =
        gram_schmidt_coefficient C j k • gramSchmidt ℝ C k := by
    unfold gram_schmidt_coefficient
    rw [coe_gramSchmidtBasis, real_inner_comm]
  rw [hterm] at hdecomp
  have hprojection :
      ∑ l ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ C l).starProjection (C j) =
        ∑ l ∈ Finset.Iio k,
          (⟪gramSchmidt ℝ C l, C j⟫_ℝ / ‖gramSchmidt ℝ C l‖ ^ 2) •
            gramSchmidt ℝ C l := by
    simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
  have hsolve :
      C j - ∑ l ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ C l).starProjection (C j) =
        gramSchmidt ℝ C j + gram_schmidt_coefficient C j k • gramSchmidt ℝ C k := by
    rw [hprojection, sub_eq_iff_eq_add]
    calc
      C j = gramSchmidt ℝ C j +
          (gram_schmidt_coefficient C j k • gramSchmidt ℝ C k +
            ∑ x ∈ Finset.Iio k,
              (⟪gramSchmidt ℝ C x, C j⟫_ℝ / ‖gramSchmidt ℝ C x‖ ^ 2) •
                gramSchmidt ℝ C x) := hdecomp
      _ = (gramSchmidt ℝ C j +
            gram_schmidt_coefficient C j k • gramSchmidt ℝ C k) +
          ∑ x ∈ Finset.Iio k,
            (⟪gramSchmidt ℝ C x, C j⟫_ℝ / ‖gramSchmidt ℝ C x‖ ^ 2) •
              gramSchmidt ℝ C x := by
        abel
  -- Subtract the common earlier-projection sum from the old adjacent decomposition.
  change gramSchmidt ℝ D k =
    gramSchmidt ℝ C j + gram_schmidt_coefficient C j k • gramSchmidt ℝ C k
  have hsum' := hsum
  rw [hDk] at hsum'
  calc
    gramSchmidt ℝ D k =
        D k - ∑ l ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ D l).starProjection (D k) :=
      gramSchmidt_def ℝ D k
    _ = C j -
        ∑ l ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ C l).starProjection (C j) := by
      rw [hDk, hsum']
    _ = gramSchmidt ℝ C j +
        gram_schmidt_coefficient C j k • gramSchmidt ℝ C k := hsolve

/-- The real cast of the
transported rational Gram matrix is the Gram matrix of the changed Euclidean basis. -/
lemma RationalBasis.changedRationalGram_map_real {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) :
    (B.changedRationalGram U).map (Rat.castHom ℝ) =
      Matrix.gram ℝ (B.basisAfterUnimodular U hU) := by
  -- Cast the matrix products, reassociate them, and identify the resulting Euclidean columns.
  have hCastU :
      (U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        U.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.map_apply]
    exact_mod_cast rfl
  have hChanged :
      (B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        B.basisMatrix.map (Rat.castHom ℝ) * U.map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul, hCastU]
  calc
    (B.changedRationalGram U).map (Rat.castHom ℝ) =
        (U.map (Int.castRingHom ℝ))ᵀ *
          (B.basisMatrix.map (Rat.castHom ℝ))ᵀ *
            B.basisMatrix.map (Rat.castHom ℝ) * U.map (Int.castRingHom ℝ) := by
      simp only [RationalBasis.changedRationalGram, RationalBasis.rationalGramMatrix,
        Matrix.map_mul, Matrix.transpose_map, hCastU]
      noncomm_ring
    _ = ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ))ᵀ *
          ((B.basisMatrix * U.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) := by
      rw [hChanged, Matrix.transpose_mul]
      noncomm_ring
    _ = Matrix.gram ℝ (B.basisAfterUnimodular U hU) := by
      rw [← Matrix.gram_euclidean_columns]
      congr 1
      funext j
      exact (B.basisAfterUnimodular_apply U hU j).symm

/-- A leading integral Gram
determinant casts to the fixed denominator power times its rational Gram determinant. -/
lemma RationalBasis.prefixGramDet_cast_rat {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    (B.prefixGramDet U j : ℚ) =
      (B.rationalGramMatrix.den : ℚ) ^ Fintype.card (Set.Iic j) *
        ((B.changedRationalGram U).submatrix
          ((↑) : Set.Iic j → Fin n) ((↑) : Set.Iic j → Fin n)).det := by
  -- Cast the principal block, use the fixed-denominator matrix identity, and take determinants.
  let f : Set.Iic j → Fin n := (↑)
  calc
    (B.prefixGramDet U j : ℚ) =
        (((B.integralGramMatrix U).submatrix f f).map
          (Int.castRingHom ℚ)).det := by
      simpa [RationalBasis.prefixGramDet] using
        (Int.castRingHom ℚ).map_det ((B.integralGramMatrix U).submatrix f f)
    _ = (((B.integralGramMatrix U).map (Int.castRingHom ℚ)).submatrix f f).det := by
      rw [Matrix.submatrix_map]
    _ = (((B.rationalGramMatrix.den : ℚ) •
          B.changedRationalGram U).submatrix f f).det := by
      rw [B.integralGramMatrix_map_ratCast U]
    _ = ((B.rationalGramMatrix.den : ℚ) •
          (B.changedRationalGram U).submatrix f f).det := by
      have hsub := Matrix.submatrix_smul
        (l := Set.Iic j) (o := Set.Iic j)
        (B.rationalGramMatrix.den : ℚ) (B.changedRationalGram U)
      exact congrArg Matrix.det (congrFun (congrFun hsub f) f)
    _ = (B.rationalGramMatrix.den : ℚ) ^ Fintype.card (Set.Iic j) *
          ((B.changedRationalGram U).submatrix f f).det := by
      rw [Matrix.det_smul]

/-- The real value of a leading
integral Gram determinant is the fixed denominator power times the Gram-Schmidt prefix product. -/
lemma RationalBasis.prefixGramDet_cast_real {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (j : Fin n) :
    (B.prefixGramDet U j : ℝ) =
      (B.rationalGramMatrix.den : ℝ) ^ Fintype.card (Set.Iic j) *
        ∏ i : Set.Iic j,
          ‖gramSchmidt ℝ (B.basisAfterUnimodular U hU) i.1‖ ^ 2 := by
  -- Cast the rational identity, identify the changed Gram matrix, then use the prefix formula.
  have hcast := congrArg (Rat.castHom ℝ) (B.prefixGramDet_cast_rat U j)
  have hdet := (Rat.castHom ℝ).map_det
    ((B.changedRationalGram U).submatrix
      ((↑) : Set.Iic j → Fin n) ((↑) : Set.Iic j → Fin n))
  have hsubmap :
      (Rat.castHom ℝ).mapMatrix ((B.changedRationalGram U).submatrix
          ((↑) : Set.Iic j → Fin n) ((↑) : Set.Iic j → Fin n)) =
        ((B.changedRationalGram U).map (Rat.castHom ℝ)).submatrix
          ((↑) : Set.Iic j → Fin n) ((↑) : Set.Iic j → Fin n) := rfl
  simp only [map_mul, map_pow] at hcast
  rw [hdet, hsubmap, B.changedRationalGram_map_real U hU,
    Matrix.submatrix_gram,
    ReasLib.GramSchmidt.det_gram_finIic_eq_prod_norm_sq] at hcast
  simpa using hcast

/-- Every leading integral Gram
determinant attached to a unimodular representative is strictly positive. -/
lemma RationalBasis.prefixGramDet_pos {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (j : Fin n) :
    0 < B.prefixGramDet U j := by
  -- Its real cast is a product of a positive denominator power and nonzero squared norms.
  have hden : (0 : ℝ) < B.rationalGramMatrix.den := by
    exact_mod_cast Nat.pos_of_ne_zero B.rationalGramMatrix.den_ne_zero
  have hprod : 0 < ∏ i : Set.Iic j,
      ‖gramSchmidt ℝ (B.basisAfterUnimodular U hU) i.1‖ ^ 2 := by
    apply Finset.prod_pos
    intro i hi
    exact sq_pos_of_pos (norm_pos_iff.mpr
      (gramSchmidt_ne_zero i.1 (B.basisAfterUnimodular U hU).linearIndependent))
  have hreal : (0 : ℝ) < B.prefixGramDet U j := by
    rw [B.prefixGramDet_cast_real U hU j]
    exact mul_pos (pow_pos hden _) hprod
  exact_mod_cast hreal

/-- Representatives with the
same Gram-Schmidt basis have equal leading integral Gram determinants. -/
lemma RationalBasis.prefixGramDet_eq_of_gramSchmidtBasis_eq {n : ℕ} (B : RationalBasis n)
    (U V : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (hgs : gramSchmidtBasis (B.basisAfterUnimodular U hU) =
      gramSchmidtBasis (B.basisAfterUnimodular V hV)) (j : Fin n) :
    B.prefixGramDet U j = B.prefixGramDet V j := by
  -- Compare real casts through the common Gram-Schmidt prefix-product formula.
  apply Int.cast_injective (α := ℝ)
  rw [B.prefixGramDet_cast_real U hU j, B.prefixGramDet_cast_real V hV j]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hiEq := congrArg
    (fun C : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) ↦ C i.1) hgs
  have hgram :
      gramSchmidt ℝ (B.basisAfterUnimodular U hU) i.1 =
        gramSchmidt ℝ (B.basisAfterUnimodular V hV) i.1 := by
    simpa only [coe_gramSchmidtBasis] using hiEq
  rw [hgram]

/-- Representatives with the
same Gram-Schmidt basis have the same natural prefix-Gram potential. -/
lemma RationalBasis.prefixGramPotential_eq_of_gramSchmidtBasis_eq {n : ℕ}
    (B : RationalBasis n) (U V : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det)
    (hgs : gramSchmidtBasis (B.basisAfterUnimodular U hU) =
      gramSchmidtBasis (B.basisAfterUnimodular V hV)) :
    B.prefixGramPotential U = B.prefixGramPotential V := by
  -- Apply the determinant equality at each prefix and sum their natural absolute values.
  unfold RationalBasis.prefixGramPotential
  apply Finset.sum_congr rfl
  intro j hj
  rw [B.prefixGramDet_eq_of_gramSchmidtBasis_eq U V hU hV hgs j]

/-- An adjacent column swap
does not change Gram–Schmidt vectors strictly before the swapped pair. -/
lemma RationalBasis.gramSchmidt_mulSwap_of_lt {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (k j l : Fin n)
    (hAdjacent : j.val = k.val + 1) (hlk : l < k) :
    gramSchmidt ℝ
        (B.basisAfterUnimodular (U * Matrix.swap ℤ k j)
          (Matrix.isUnit_det_mul_swap U hU k j)) l =
      gramSchmidt ℝ (B.basisAfterUnimodular U hU) l := by
  -- Every vector through `l` lies before both swapped indices, so the two prefixes coincide.
  apply ReasLib.GramSchmidt.gramSchmidt_eq_of_eqOn_Iic
  intro a hal
  rw [B.basisAfterUnimodular_mulSwap_apply U hU k j a,
    Equiv.swap_apply_of_ne_of_ne]
  · exact ne_of_lt (hal.trans_lt hlk)
  · intro haj
    subst a
    omega

/-- A prefix strictly before
an adjacent column swap has the same leading integral Gram determinant. -/
lemma RationalBasis.prefixGramDet_mulSwap_eq_of_lt {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (k j l : Fin n) (hkj : k < j) (hlk : l < k) :
    B.prefixGramDet (U * Matrix.swap ℤ k j) l = B.prefixGramDet U l := by
  -- Every row and column in the leading block avoids both exchanged indices.
  unfold RationalBasis.prefixGramDet
  rw [B.integralGramMatrix_mulSwap U k j]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply]
  have hak : a.1 ≠ k := by
    intro hak
    subst k
    exact (not_lt_of_ge a.2) hlk
  have haj : a.1 ≠ j := by
    intro haj
    subst j
    exact (not_lt_of_ge a.2) (hlk.trans hkj)
  have hbk : b.1 ≠ k := by
    intro hbk
    subst k
    exact (not_lt_of_ge b.2) hlk
  have hbj : b.1 ≠ j := by
    intro hbj
    subst j
    exact (not_lt_of_ge b.2) (hlk.trans hkj)
  rw [Matrix.mul_swap_of_ne hbk hbj, Matrix.swap_mul_of_ne hak haj]

/-- A prefix containing both
members of an adjacent column swap has the same leading integral Gram determinant. -/
lemma RationalBasis.prefixGramDet_mulSwap_eq_of_le {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (k j l : Fin n) (hkj : k < j) (hjl : j ≤ l) :
    B.prefixGramDet (U * Matrix.swap ℤ k j) l = B.prefixGramDet U l := by
  -- Restrict the ambient swap to the prefix and use determinant invariance under reindexing.
  have hkl : k ≤ l := hkj.le.trans hjl
  let ks : Set.Iic l := ⟨k, hkl⟩
  let js : Set.Iic l := ⟨j, hjl⟩
  let e : Set.Iic l ≃ Set.Iic l := Equiv.swap ks js
  have hcoe (a : Set.Iic l) :
      ((e a : Set.Iic l) : Fin n) = Equiv.swap k j a.1 := by
    by_cases hak : a = ks
    · subst a
      simp [e, ks, js]
    · by_cases haj : a = js
      · subst a
        simp [e, ks, js]
      · have hak' : a.1 ≠ k := by
          intro ha
          apply hak
          exact Subtype.ext ha
        have haj' : a.1 ≠ j := by
          intro ha
          apply haj
          exact Subtype.ext ha
        rw [Equiv.swap_apply_of_ne_of_ne hak haj,
          Equiv.swap_apply_of_ne_of_ne hak' haj']
  have hblock :
      ((Matrix.swap ℤ k j * B.integralGramMatrix U * Matrix.swap ℤ k j).submatrix
          ((↑) : Set.Iic l → Fin n) ((↑) : Set.Iic l → Fin n)) =
        ((B.integralGramMatrix U).submatrix
          ((↑) : Set.Iic l → Fin n) ((↑) : Set.Iic l → Fin n)).submatrix e e := by
    ext a b
    simp only [Matrix.submatrix_apply]
    rw [Matrix.mul_swap_apply_equiv, Matrix.swap_mul_apply_equiv, hcoe, hcoe]
  unfold RationalBasis.prefixGramDet
  rw [B.integralGramMatrix_mulSwap U k j, hblock,
    Matrix.det_submatrix_equiv_self]

/-- A violated adjacent Lovász
comparison strictly decreases the unique leading Gram determinant ending at the lower index. -/
lemma RationalBasis.prefixGramDet_mulSwap_lt {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (k j : Fin n)
    (hAdjacent : j.val = k.val + 1)
    (hViolation :
      ‖gramSchmidtBasis (B.basisAfterUnimodular U hU) j +
          gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k •
            gramSchmidtBasis (B.basisAfterUnimodular U hU) k‖ <
        ‖gramSchmidtBasis (B.basisAfterUnimodular U hU) k‖) :
    B.prefixGramDet (U * Matrix.swap ℤ k j) k < B.prefixGramDet U k := by
  -- Compare the cast prefix products: all earlier factors agree and the final factor decreases.
  let hS := Matrix.isUnit_det_mul_swap U hU k j
  let C := B.basisAfterUnimodular U hU
  let D := B.basisAfterUnimodular (U * Matrix.swap ℤ k j) hS
  have hprod :
      (∏ i : Set.Iic k, ‖gramSchmidt ℝ D i.1‖ ^ 2) <
        ∏ i : Set.Iic k, ‖gramSchmidt ℝ C i.1‖ ^ 2 := by
    apply Finset.prod_lt_prod₀
    · intro i hi
      exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i.1 D.linearIndependent))
    · intro i hi
      by_cases hik : i.1 = k
      · rw [hik]
        have hcritical := B.gramSchmidt_mulSwap_current U hU k j hAdjacent
        have hsq := (sq_lt_sq₀
          (norm_nonneg (gramSchmidtBasis (B.basisAfterUnimodular U hU) j +
            gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k •
              gramSchmidtBasis (B.basisAfterUnimodular U hU) k))
          (norm_nonneg (gramSchmidtBasis (B.basisAfterUnimodular U hU) k))).mpr hViolation
        dsimp [C, D, hS]
        rw [hcritical]
        simpa only [coe_gramSchmidtBasis] using hsq.le
      · have hil : i.1 < k := by
          have hile : i.1 ≤ k := i.2
          exact lt_of_le_of_ne hile hik
        have heq := B.gramSchmidt_mulSwap_of_lt U hU k j i.1 hAdjacent hil
        dsimp [C, D, hS]
        rw [heq]
    · let top : Set.Iic k := ⟨k, le_refl k⟩
      refine ⟨top, Finset.mem_univ top, ?_⟩
      have hcritical := B.gramSchmidt_mulSwap_current U hU k j hAdjacent
      have hsq := (sq_lt_sq₀
        (norm_nonneg (gramSchmidtBasis (B.basisAfterUnimodular U hU) j +
          gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k •
            gramSchmidtBasis (B.basisAfterUnimodular U hU) k))
        (norm_nonneg (gramSchmidtBasis (B.basisAfterUnimodular U hU) k))).mpr hViolation
      dsimp [C, D, hS, top]
      rw [hcritical]
      simpa only [coe_gramSchmidtBasis] using hsq
  have hden : (0 : ℝ) < B.rationalGramMatrix.den := by
    exact_mod_cast Nat.pos_of_ne_zero B.rationalGramMatrix.den_ne_zero
  have hreal :
      (B.prefixGramDet (U * Matrix.swap ℤ k j) k : ℝ) <
        (B.prefixGramDet U k : ℝ) := by
    rw [B.prefixGramDet_cast_real (U * Matrix.swap ℤ k j) hS k,
      B.prefixGramDet_cast_real U hU k]
    exact mul_lt_mul_of_pos_left hprod (pow_pos hden _)
  exact_mod_cast hreal

/-- A violated adjacent Lovász
comparison strictly decreases the natural prefix-Gram potential. -/
lemma RationalBasis.prefixGramPotential_mulSwap_lt {n : ℕ} (B : RationalBasis n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (k j : Fin n)
    (hAdjacent : j.val = k.val + 1)
    (hViolation :
      ‖gramSchmidtBasis (B.basisAfterUnimodular U hU) j +
          gram_schmidt_coefficient (B.basisAfterUnimodular U hU) j k •
            gramSchmidtBasis (B.basisAfterUnimodular U hU) k‖ <
        ‖gramSchmidtBasis (B.basisAfterUnimodular U hU) k‖) :
    B.prefixGramPotential (U * Matrix.swap ℤ k j) < B.prefixGramPotential U := by
  -- All summands except the critical prefix agree; positivity turns its integer decrease into a
  -- strict decrease of natural absolute values.
  have hkj : k < j := by
    omega
  have hcritical := B.prefixGramDet_mulSwap_lt U hU k j hAdjacent hViolation
  have hS := Matrix.isUnit_det_mul_swap U hU k j
  have hcriticalPos := B.prefixGramDet_pos (U * Matrix.swap ℤ k j) hS k
  have holdPos := B.prefixGramDet_pos U hU k
  have hnatCritical :
      (B.prefixGramDet (U * Matrix.swap ℤ k j) k).natAbs <
        (B.prefixGramDet U k).natAbs := by
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hcriticalPos.le hcritical
  have hother (l : Fin n) (hlk : l ≠ k) :
      B.prefixGramDet (U * Matrix.swap ℤ k j) l = B.prefixGramDet U l := by
    by_cases hlt : l < k
    · exact B.prefixGramDet_mulSwap_eq_of_lt U k j l hkj hlt
    · have hjl : j ≤ l := by
        omega
      exact B.prefixGramDet_mulSwap_eq_of_le U k j l hkj hjl
  unfold RationalBasis.prefixGramPotential
  have hsumNew :
      ∑ l, (B.prefixGramDet (U * Matrix.swap ℤ k j) l).natAbs =
        (∑ l ∈ Finset.univ.erase k,
          (B.prefixGramDet (U * Matrix.swap ℤ k j) l).natAbs) +
            (B.prefixGramDet (U * Matrix.swap ℤ k j) k).natAbs :=
    (Finset.sum_erase_add (s := Finset.univ)
      (f := fun l : Fin n ↦ (B.prefixGramDet (U * Matrix.swap ℤ k j) l).natAbs)
      (Finset.mem_univ k)).symm
  have hsumOld :
      ∑ l, (B.prefixGramDet U l).natAbs =
        (∑ l ∈ Finset.univ.erase k, (B.prefixGramDet U l).natAbs) +
          (B.prefixGramDet U k).natAbs :=
    (Finset.sum_erase_add (s := Finset.univ)
      (f := fun l : Fin n ↦ (B.prefixGramDet U l).natAbs)
      (Finset.mem_univ k)).symm
  have herase :
      ∑ l ∈ Finset.univ.erase k,
          (B.prefixGramDet (U * Matrix.swap ℤ k j) l).natAbs =
        ∑ l ∈ Finset.univ.erase k, (B.prefixGramDet U l).natAbs := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hother l (Finset.ne_of_mem_erase hl)]
  rw [hsumNew, hsumOld, herase]
  exact Nat.add_lt_add_left hnatCritical _

/-- Every rational lattice admits
a basis satisfying both Lovász reduction conditions. -/
theorem RationalBasis.exists_reducedBasis_sameLattice {n : ℕ} (B : RationalBasis n) :
    ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (EuclideanSpace.equiv (Fin n) ℝ).symm ''
          matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range b) ∧
      IsReducedBasis b := by
  classical
  -- Choose a unimodular representative whose natural prefix-Gram potential is minimal.
  let Attainable : ℕ → Prop := fun p ↦
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ B.prefixGramPotential U = p
  have hOne : IsUnit (1 : Matrix (Fin n) (Fin n) ℤ).det := by
    simp
  have hAttainable : ∃ p, Attainable p := by
    refine ⟨B.prefixGramPotential 1, ?_⟩
    refine ⟨1, hOne, ?_⟩
    rfl
  have hchosen := Nat.find_spec hAttainable
  dsimp [Attainable] at hchosen
  obtain ⟨U, hU, hUmin⟩ := hchosen
  -- Size reduction uses only lower-triangular shears, so it preserves the chosen potential.
  obtain ⟨V, hV, hgs, hconditionI⟩ := B.exists_sizeReducedUnimodular U hU
  have hpotentialEq : B.prefixGramPotential U = B.prefixGramPotential V :=
    B.prefixGramPotential_eq_of_gramSchmidtBasis_eq U V hU hV hgs
  have hVmin : B.prefixGramPotential V = Nat.find hAttainable := by
    rw [← hUmin]
    exact hpotentialEq.symm
  have hconditionII :
      basis_reduction_condition_ii (B.basisAfterUnimodular V hV) := by
    unfold basis_reduction_condition_ii
    intro q
    have hkBound : q.val < n := Nat.lt_of_lt_pred q.2
    have hjBound : q.val + 1 < n := Nat.succ_lt_of_lt_pred q.2
    let k : Fin n := ⟨q.val, hkBound⟩
    let j : Fin n := ⟨q.val + 1, hjBound⟩
    change ‖gramSchmidtBasis (B.basisAfterUnimodular V hV) k‖ ≤
      ‖gramSchmidtBasis (B.basisAfterUnimodular V hV) j +
        gram_schmidt_coefficient (B.basisAfterUnimodular V hV) j k •
          gramSchmidtBasis (B.basisAfterUnimodular V hV) k‖
    by_contra hstop
    have hAdjacent : j.val = k.val + 1 := by
      rfl
    have hViolation :
        ‖gramSchmidtBasis (B.basisAfterUnimodular V hV) j +
            gram_schmidt_coefficient (B.basisAfterUnimodular V hV) j k •
              gramSchmidtBasis (B.basisAfterUnimodular V hV) k‖ <
          ‖gramSchmidtBasis (B.basisAfterUnimodular V hV) k‖ :=
      lt_of_not_ge hstop
    have hdecrease :=
      B.prefixGramPotential_mulSwap_lt V hV k j hAdjacent hViolation
    have hSwapUnit := Matrix.isUnit_det_mul_swap V hV k j
    have hCandidate : Attainable (B.prefixGramPotential (V * Matrix.swap ℤ k j)) := by
      refine ⟨V * Matrix.swap ℤ k j, hSwapUnit, ?_⟩
      rfl
    have hminimal :
        Nat.find hAttainable ≤ B.prefixGramPotential (V * Matrix.swap ℤ k j) :=
      Nat.find_min' hAttainable hCandidate
    have hVle :
        B.prefixGramPotential V ≤ B.prefixGramPotential (V * Matrix.swap ℤ k j) := by
      rw [hVmin]
      exact hminimal
    exact (not_lt_of_ge hVle) hdecrease
  -- The minimizing representative spans the original lattice and satisfies both conditions.
  refine ⟨B.basisAfterUnimodular V hV, ?_, ?_⟩
  · exact B.basisAfterUnimodular_span V hV
  · exact isReducedBasis_iff.mpr ⟨hconditionI, hconditionII⟩
