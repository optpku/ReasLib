/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.RationalBasisReduction
import ReasLib.Algebra.Module.ZLattice.Rounding
import ReasLib.LinearAlgebra.Matrix.GeneratedLattice
import ReasLib.LinearAlgebra.Matrix.HadamardBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A transference bound for rational lattices

If the column lattice of a nonsingular rational `n × n` matrix `C` misses a
closed unit ball and `n > 0`, its dual lattice contains a short nonzero vector.
The vector is obtained by applying the inverse transpose of `C` to an integer
vector. Twice its Euclidean norm is at most `n · 2^(n(n - 1)/4)`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.1.2.
-/

public section

open Module
open ReasLib.Optimization.IntegerProgramming.BasisReduction
open scoped BigOperators Matrix

/-- If the column lattice of a nonsingular rational matrix of positive dimension avoids the closed
unit ball centered at `u`, the inverse transpose sends some nonzero integer vector to a vector with
twice its Euclidean norm at most `n * 2^(n*(n-1)/4)`. -/
theorem Matrix.exists_short_inv_transpose_intVector
    {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℚ)
    (u : Fin n → ℝ)
    (hn : n ≠ 0)
    (hdet : IsUnit C.det)
    (havoid : ∀ z : Fin n → ℤ,
      1 < ‖(WithLp.toLp 2
        (C.map (Rat.castHom ℝ) *ᵥ (Int.cast ∘ z) - u) :
          EuclideanSpace ℝ (Fin n))‖) :
    ∃ d : Fin n → ℤ,
      d ≠ 0 ∧
        2 * ‖(WithLp.toLp 2
          (((C.map (Rat.castHom ℝ)).transpose)⁻¹ *ᵥ (Int.cast ∘ d)) :
            EuclideanSpace ℝ (Fin n))‖ ≤
          (n : ℝ) * Real.rpow 2 ((((n * (n - 1) : ℕ) : ℝ)) / 4) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := C.map (Rat.castHom ℝ)
  have hA : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    have hdet_map : A.det = (Rat.castHom ℝ) C.det := by
      exact ((Rat.castHom ℝ).map_det C).symm
    rw [hdet_map]
    intro hzero
    apply hdet.ne_zero
    exact (Rat.castHom ℝ).injective (by simpa using hzero)
  let input : RationalBasis n := ⟨C, hdet⟩
  obtain ⟨b, hbspan, hbreduced⟩ := input.exists_reducedBasis_sameLattice
  let B : Matrix (Fin n) (Fin n) ℝ := Module.Basis.euclideanCoordinateMatrix b
  have hB : IsUnit B.det := by
    simpa [B] using Module.Basis.isUnit_det_euclideanCoordinateMatrix b
  have hspanB :
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' matrix_generated_lattice B =
        Submodule.span ℤ (Set.range b) := by
    simpa [B] using Module.Basis.image_euclideanCoordinateMatrix_lattice b
  have hspanRaw : matrix_generated_lattice A = matrix_generated_lattice B := by
    -- Both raw column lattices have the same injective image in Euclidean space.
    apply SetLike.ext'
    apply (EuclideanSpace.equiv (Fin n) ℝ).symm.injective.image_injective
    simpa [A, input] using hbspan.trans hspanB.symm
  obtain ⟨U, hU, hBU⟩ :=
    (span_cols_eq_iff_exists_unimodular_right_mul A B hA).mp hspanRaw
  let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have havoidBasis : ∀ z : Fin n → ℤ,
      1 < ‖(∑ i, (z i : ℝ) • b i) - uE‖ := by
    intro z
    have hsum_mem : (∑ i, (z i : ℝ) • b i) ∈ Submodule.span ℤ (Set.range b) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨z, ?_⟩
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (IsScalarTower.algebraMap_smul ℝ (z i) (b i)).symm
    have hsum_image :
        (∑ i, (z i : ℝ) • b i) ∈
          (EuclideanSpace.equiv (Fin n) ℝ).symm '' matrix_generated_lattice A := by
      rw [hbspan]
      exact hsum_mem
    rcases hsum_image with ⟨x, hx, hxsum⟩
    rcases mem_matrix_generated_lattice_iff.mp hx with ⟨z', hxz'⟩
    have hxz'' : x = A *ᵥ (fun i ↦ (z' i : ℝ)) := hxz'
    have hcast : (fun i ↦ (z' i : ℝ)) = (Int.cast ∘ z' : Fin n → ℝ) := by
      funext i
      rfl
    have hvector :
        (WithLp.toLp 2 (A *ᵥ (Int.cast ∘ z') - u) : EuclideanSpace ℝ (Fin n)) =
          (∑ i, (z i : ℝ) • b i) - uE := by
      rw [← hcast, ← hxz'']
      simpa [uE] using congrArg (fun y ↦ y - uE) hxsum
    rw [← hvector]
    simpa [A] using havoid z'
  obtain ⟨i, hiLong⟩ := Module.Basis.exists_two_lt_card_mul_norm_of_avoidance b uE hn havoidBasis
  let q : Fin n → ℝ := (B.transpose)⁻¹ *ᵥ Pi.single i 1
  have hqNorm_nonneg :
      0 ≤ ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
  have hdetAbs_pos : 0 < |B.det| := abs_pos.mpr hB.ne_zero
  have hcofactor :
      ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ * |B.det| ≤
        ∏ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (B.col j)‖ := by
    simpa [q] using Matrix.inv_transpose_column_norm_mul_abs_det_le_prod_erase B hB i
  have hcolumnNorm (j : Fin n) : ‖WithLp.toLp 2 (B.col j)‖ = ‖b j‖ := by
    simpa [B] using congrArg norm (Module.Basis.euclideanCoordinateMatrix_col_toLp b j)
  let reductionFactor : ℝ := Real.rpow 2 (((n : ℝ) * (n - 1)) / 4)
  have hproduct :
      (∏ j : Fin n, ‖WithLp.toLp 2 (B.col j)‖) ≤ reductionFactor * |B.det| := by
    simp_rw [hcolumnNorm]
    simpa only [reductionFactor, B, Module.Basis.euclideanCoordinateMatrix,
      Module.Basis.det_apply] using
      hbreduced.prod_norm_le_rpow_mul_abs_det b (EuclideanSpace.basisFun (Fin n) ℝ)
  have hproductSplit :
      (∏ j : Fin n, ‖WithLp.toLp 2 (B.col j)‖) =
        ‖b i‖ * ∏ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (B.col j)‖ := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ ‖WithLp.toLp 2 (B.col j)‖) (Finset.mem_univ i), hcolumnNorm]
  have hdualTimesColumn :
      ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ * ‖b i‖ ≤ reductionFactor := by
    apply le_of_mul_le_mul_right _ hdetAbs_pos
    calc
      (‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ * ‖b i‖) * |B.det| =
          ‖b i‖ *
            (‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ * |B.det|) := by ring
      _ ≤ ‖b i‖ * ∏ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (B.col j)‖ :=
        mul_le_mul_of_nonneg_left hcofactor (norm_nonneg _)
      _ = ∏ j : Fin n, ‖WithLp.toLp 2 (B.col j)‖ := hproductSplit.symm
      _ ≤ reductionFactor * |B.det| := hproduct
  have hshort :
      2 * ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ ≤
        (n : ℝ) * reductionFactor := by
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  let Utr : Matrix (Fin n) (Fin n) ℤ := U.transpose
  have hUtr : IsUnit Utr.det := by
    simpa [Utr] using Matrix.isUnit_det_transpose U hU
  let V : Matrix (Fin n) (Fin n) ℤ := Utr⁻¹
  let d : Fin n → ℤ := V *ᵥ Pi.single i 1
  have hd_ne : d ≠ 0 := by
    have hrecover : Utr *ᵥ d = Pi.single i 1 := by
      calc
        Utr *ᵥ d = (Utr * V) *ᵥ Pi.single i 1 := by
          change Utr *ᵥ (V *ᵥ Pi.single i 1) = _
          rw [← Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single i 1 := by
          change (Utr * Utr⁻¹) *ᵥ Pi.single i 1 = _
          rw [Matrix.mul_nonsing_inv _ hUtr]
        _ = Pi.single i 1 := Matrix.one_mulVec _
    intro hd
    have hi := congrFun hrecover i
    simp [hd] at hi
  have hBq : B.transpose *ᵥ q = Pi.single i 1 := by
    calc
      B.transpose *ᵥ q = (B.transpose * (B.transpose)⁻¹) *ᵥ Pi.single i 1 := by
        change B.transpose *ᵥ ((B.transpose)⁻¹ *ᵥ Pi.single i 1) = _
        rw [← Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 := by
        rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_transpose B hB)]
      _ = Pi.single i 1 := Matrix.one_mulVec _
  have htransposeBU : B.transpose = Utr.map (Int.castRingHom ℝ) * A.transpose := by
    calc
      B.transpose = (A * U.map (Int.castRingHom ℝ)).transpose :=
        congrArg Matrix.transpose hBU
      _ = (U.map (Int.castRingHom ℝ)).transpose * A.transpose := Matrix.transpose_mul _ _
      _ = Utr.map (Int.castRingHom ℝ) * A.transpose := by
        rw [← Matrix.transpose_map]
  have hUtrAq :
      Utr.map (Int.castRingHom ℝ) *ᵥ (A.transpose *ᵥ q) = Pi.single i 1 := by
    calc
      Utr.map (Int.castRingHom ℝ) *ᵥ (A.transpose *ᵥ q) =
          (Utr.map (Int.castRingHom ℝ) * A.transpose) *ᵥ q := by
            exact Matrix.mulVec_mulVec _ _ _
      _ = B.transpose *ᵥ q := by rw [← htransposeBU]
      _ = Pi.single i 1 := hBq
  have hVUtr :
      V.map (Int.castRingHom ℝ) * Utr.map (Int.castRingHom ℝ) = 1 := by
    rw [← Matrix.map_mul]
    simp [V, Matrix.nonsing_inv_mul _ hUtr]
  have hcast_d :
      Int.cast ∘ d = V.map (Int.castRingHom ℝ) *ᵥ Pi.single i 1 := by
    funext j
    simpa [d] using
      (RingHom.map_mulVec (Int.castRingHom ℝ) V (Pi.single i 1) j)
  have hAq : A.transpose *ᵥ q = Int.cast ∘ d := by
    calc
      A.transpose *ᵥ q =
          (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (A.transpose *ᵥ q) := by simp
      _ = (V.map (Int.castRingHom ℝ) * Utr.map (Int.castRingHom ℝ)) *ᵥ
          (A.transpose *ᵥ q) := by rw [hVUtr]
      _ = V.map (Int.castRingHom ℝ) *ᵥ
          (Utr.map (Int.castRingHom ℝ) *ᵥ (A.transpose *ᵥ q)) := by
            exact (Matrix.mulVec_mulVec _ _ _).symm
      _ = V.map (Int.castRingHom ℝ) *ᵥ Pi.single i 1 := by rw [hUtrAq]
      _ = Int.cast ∘ d := hcast_d.symm
  have hqTarget : (A.transpose)⁻¹ *ᵥ (Int.cast ∘ d) = q := by
    calc
      (A.transpose)⁻¹ *ᵥ (Int.cast ∘ d) =
          (A.transpose)⁻¹ *ᵥ (A.transpose *ᵥ q) := by rw [hAq]
      _ = ((A.transpose)⁻¹ * A.transpose) *ᵥ q := by
            rw [← Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ q := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose A hA)]
      _ = q := Matrix.one_mulVec _
  refine ⟨d, hd_ne, ?_⟩
  rw [show C.map (Rat.castHom ℝ) = A by rfl, hqTarget]
  have hexponent :
      (((n : ℝ) * (n - 1)) / 4) = (((n * (n - 1) : ℕ) : ℝ) / 4) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
  simpa [reductionFactor, hexponent] using hshort
