/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Subdeterminant

import ReasLib.Analysis.Convex.PolyhedralExtremeRay
import ReasLib.Geometry.Convex.Cone.Caratheodory
import ReasLib.Optimization.IntegerProgramming.KernelExtremeRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sign-compatible decomposition in a left kernel

The sign-compatible kernel cone of a vector consists of left-kernel vectors
with the same weak coordinate signs, including zeros wherever the given vector
vanishes. For an integral matrix with `m` rows and an absolute subdeterminant
bound `Δ`, a real left-kernel vector with a coordinate of magnitude greater
than `m * Δ` admits a nonzero integer left-kernel summand. Both the summand and
the remainder belong to the original sign-compatible cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.2.
-/

open scoped Matrix

public section

namespace Matrix

variable {m nC : ℕ}

/-- The left kernel vectors with the same weak coordinate signs as `u`.
At a zero coordinate of `u`, these vectors must also vanish. -/
@[expose] def signCompatibleKernelCone
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (u : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {w | w ᵥ* A_C = 0 ∧
    ∀ i : Fin m, (0 ≤ u i → 0 ≤ w i) ∧ (u i ≤ 0 → w i ≤ 0)}

/-- Coercion to `ℝ` reflects nonzeroness of an integer vector. -/
private theorem intCastVector_ne_zero
    {z : Fin m → ℤ}
    (hz : z ≠ 0) :
    (fun i ↦ (z i : ℝ)) ≠ 0 := by
  intro hcast
  apply hz
  ext i
  have hi : (z i : ℝ) = 0 := by simpa using congrFun hcast i
  exact_mod_cast hi

/-- Transpose an integer matrix and multiply each resulting column by its prescribed sign. -/
private def signedTransposeMatrix
    (A : Matrix (Fin m) (Fin nC) ℤ)
    (sign : Fin m → ℤ) : Matrix (Fin nC) (Fin m) ℤ :=
  fun j i ↦ sign i * A i j

/-- Transposing and signing columns preserves the common upper bound on the absolute values
of square subdeterminants. -/
private theorem abs_subdet_signedTransposeMatrix_le
    (A : Matrix (Fin m) (Fin nC) ℤ)
    (sign : Fin m → ℤ)
    (hsign : ∀ i, |sign i| = 1)
    (D : ℤ)
    (hbound : ∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin nC),
      |(A.submatrix rows cols).det| ≤ D)
    {k : ℕ}
    (rows : Fin k ↪ Fin nC)
    (cols : Fin k ↪ Fin m) :
    |((signedTransposeMatrix A sign).submatrix rows cols).det| ≤ D := by
  let base : Matrix (Fin k) (Fin k) ℤ := (A.submatrix cols rows).transpose
  let selectedSign : Fin k → ℤ := fun j ↦ sign (cols j)
  have hmatrix :
      (signedTransposeMatrix A sign).submatrix rows cols =
        base * Matrix.diagonal selectedSign := by
    ext i j
    simp [signedTransposeMatrix, base, selectedSign, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_comm]
  have hdiag_abs : |(Matrix.diagonal selectedSign).det| = 1 := by
    calc
      |(Matrix.diagonal selectedSign).det| = ∏ j, |selectedSign j| := by
        rw [Matrix.det_diagonal, Finset.abs_prod]
      _ = 1 := by simp [selectedSign, hsign]
  have hbase_det : base.det = (A.submatrix cols rows).det := by
    exact Matrix.det_transpose (A.submatrix cols rows)
  calc
    |((signedTransposeMatrix A sign).submatrix rows cols).det| =
        |base.det| * |(Matrix.diagonal selectedSign).det| := by
          rw [hmatrix, Matrix.det_mul, abs_mul]
    _ = |base.det| := by rw [hdiag_abs, mul_one]
    _ = |(A.submatrix cols rows).det| := by rw [hbase_det]
    _ ≤ D := hbound cols rows

/-- If a coordinate of a real left-kernel vector exceeds `m * Δ` in magnitude for an
entrywise integral matrix with largest absolute square subdeterminant bound `Δ`,
one can subtract a nonzero integer left-kernel vector with both the summand and
the remainder having the original weak coordinate signs. -/
theorem existsIntegralKernelSplitOfCoordinateExceeds
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (u : Fin m → ℝ)
    (hA_C_int : ∀ i : Fin m, ∀ j : Fin nC, ∃ z : ℤ, A_C i j = (z : ℝ))
    (hDelta : IsLargestAbsSubdeterminantBound A_C Δ)
    (huKernel : u ᵥ* A_C = 0)
    (i : Fin m)
    (hi : (m : ℝ) * Δ < |u i|) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧
      (fun j ↦ (z j : ℝ)) ∈ signCompatibleKernelCone A_C u ∧
      (u - fun j ↦ (z j : ℝ)) ∈ signCompatibleKernelCone A_C u := by
  classical
  obtain ⟨A_Z, D, hA_Z, hD_cast, _, hA_Z_bound⟩ :=
    IsLargestAbsSubdeterminantBound.exists_intCast A_C hA_C_int hDelta
  let sign : Fin m → ℤ := fun j ↦ if 0 ≤ u j then 1 else -1
  let B : Matrix (Fin nC) (Fin m) ℤ := signedTransposeMatrix A_Z sign
  let x : Fin m → ℝ := fun j ↦ |u j|
  let M : Matrix (Fin ((nC + nC) + m)) (Fin m) ℝ :=
    (LinearProgramming.nonnegativeKernelConstraintMatrix B).map (Int.castRingHom ℝ)
  let C : Set (Fin m → ℝ) := primal_feasible_region M 0
  have hC_eq :
      LinearProgramming.standardEqualityForm (B.map (Int.castRingHom ℝ)) 0 = C :=
    LinearProgramming.standardEqualityForm_eq_kernelConstraintPolyhedron B
  have mem_C_iff {y : Fin m → ℝ} :
      y ∈ C ↔ (B.map (Int.castRingHom ℝ)) *ᵥ y = 0 ∧ 0 ≤ y := by
    rw [← hC_eq, LinearProgramming.mem_standardEqualityForm_iff]
  -- Signing coordinates transports `u` to its absolute-value vector in a pointed
  -- nonnegative kernel cone whose defining matrix is integral.
  have hsign_abs : ∀ j, |sign j| = 1 := by
    intro j
    by_cases hj : 0 ≤ u j
    · simp [sign, hj]
    · simp [sign, hj]
  have hB_bound :
      ∀ ⦃k : ℕ⦄ (rows : Fin k ↪ Fin nC) (cols : Fin k ↪ Fin m),
        |(B.submatrix rows cols).det| ≤ D := by
    intro k rows cols
    exact abs_subdet_signedTransposeMatrix_le
      A_Z sign hsign_abs D hA_Z_bound rows cols
  obtain ⟨D', hD', hD'_le⟩ := exists_isLargestAbsSubdeterminant_le B D hB_bound
  have hx_kernel : (B.map (Int.castRingHom ℝ)) *ᵥ x = 0 := by
    ext j
    have huj : (u ᵥ* A_C) j = 0 := by
      simpa using congrFun huKernel j
    calc
      ((B.map (Int.castRingHom ℝ)) *ᵥ x) j = ∑ k, u k * A_C k j := by
        rw [Matrix.mulVec]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases huk : 0 ≤ u k
        · simp [B, signedTransposeMatrix, sign, x, huk, abs_of_nonneg huk, hA_Z]
          ring
        · have huk_nonpos : u k ≤ 0 := le_of_not_ge huk
          simp [B, signedTransposeMatrix, sign, x, huk, abs_of_nonpos huk_nonpos, hA_Z]
          ring
      _ = (u ᵥ* A_C) j := by simp [Matrix.vecMul, dotProduct]
      _ = 0 := huj
  have hx_mem : x ∈ C := by
    apply mem_C_iff.2
    exact ⟨hx_kernel, fun j ↦ abs_nonneg (u j)⟩
  have hC_polyhedral : is_polyhedral_cone C := by
    exact (is_polyhedral_cone_iff).2 ⟨(nC + nC) + m, M, rfl⟩
  have hC_pointed : is_pointed ℝ C := by
    exact LinearProgramming.nonnegativeKernelConstraintPolyhedron_pointed B
  obtain ⟨k, gen, hC_gen, hgen_extreme⟩ :=
    existsExtremeRayGeneratingFamilyOfPointedPolyhedralCone C hC_polyhedral hC_pointed
  have hx_hull : x ∈ PointedCone.hull ℝ (Set.range gen) := by
    change x ∈ Conic.finitelyGeneratedCone (R := ℝ) gen
    exact hC_gen ▸ hx_mem
  obtain ⟨q, rays, hrays_range, hrays_independent, hq_span,
      coeff, hcoeff_nonneg, hx_sum⟩ :=
    PointedCone.exists_linearIndependent_conicCombination hx_hull
  -- Conic Carathéodory leaves at most `m` independent extreme rays in the representation.
  have hrays_extreme : ∀ j : Fin q, IsExtremeRayOfCone C (rays j) := by
    intro j
    rcases hrays_range j with ⟨t, ht⟩
    rw [← ht]
    exact hgen_extreme t
  have hq_le_m : q ≤ m := by
    calc
      q ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range gen)) := hq_span
      _ ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
      _ = m := by simp [Module.finrank_fintype_fun_eq_card]
  choose rayGenerator hsame hgenerator_ne hgenerator_bounds using
    fun j : Fin q ↦
      LinearProgramming.exists_boundedIntegralGenerator_of_extremeRay
        B D' hD' (hC_eq.symm ▸ hrays_extreme j)
  have hgeneratorCast_ne :
      ∀ j : Fin q, (fun s ↦ (rayGenerator j s : ℝ)) ≠ 0 := by
    intro j
    exact intCastVector_ne_zero (hgenerator_ne j)
  have hrays_ne : ∀ j : Fin q, rays j ≠ 0 := by
    intro j
    exact extremeRay_ne_zero (hrays_extreme j)
  choose scale hscale_pos hrays_scale using
    fun j : Fin q ↦ (hsame j).exists_pos_right (hrays_ne j) (hgeneratorCast_ne j)
  let adjustedCoeff : Fin q → ℝ := fun j ↦ coeff j * scale j
  -- Replace each real extreme ray by its bounded integral same-ray generator and absorb
  -- the positive rescaling into the coefficient.
  have hadjustedCoeff_nonneg : ∀ j, 0 ≤ adjustedCoeff j := by
    intro j
    exact mul_nonneg (hcoeff_nonneg j) (hscale_pos j).le
  have hx_adjusted_sum :
      x = ∑ j, adjustedCoeff j • (fun s ↦ (rayGenerator j s : ℝ)) := by
    rw [hx_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hrays_scale j]
    simp [adjustedCoeff, smul_smul]
  have hlargeCoeff : ∃ j : Fin q, 1 < adjustedCoeff j := by
    by_contra hnone
    push Not at hnone
    have hterm_bound : ∀ j : Fin q,
        adjustedCoeff j * (rayGenerator j i : ℝ) ≤ Δ := by
      intro j
      have hgen_nonneg : (0 : ℝ) ≤ (rayGenerator j i : ℝ) := by
        exact_mod_cast (hgenerator_bounds j i).1
      have hgen_le : (rayGenerator j i : ℝ) ≤ Δ := by
        rw [← hD_cast]
        exact_mod_cast ((hgenerator_bounds j i).2.trans hD'_le)
      nlinarith [hadjustedCoeff_nonneg j, hnone j]
    have hsum_bound :
        ∑ j : Fin q, adjustedCoeff j * (rayGenerator j i : ℝ) ≤ (q : ℝ) * Δ := by
      calc
        ∑ j : Fin q, adjustedCoeff j * (rayGenerator j i : ℝ) ≤
            ∑ _j : Fin q, Δ := Finset.sum_le_sum fun j _ ↦ hterm_bound j
        _ = (q : ℝ) * Δ := by simp
    have hx_i : x i =
        ∑ j : Fin q, adjustedCoeff j * (rayGenerator j i : ℝ) := by
      have hi_eq := congrFun hx_adjusted_sum i
      simpa [Pi.smul_apply, smul_eq_mul] using hi_eq
    have hq_real : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hq_le_m
    have hzero_le_one : (0 : ℝ) ≤ 1 := zero_le_one
    have hDelta_nonneg : 0 ≤ Δ := le_trans hzero_le_one hDelta.one_le
    have hqm : (q : ℝ) * Δ ≤ (m : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right hq_real hDelta_nonneg
    have hx_bound : x i ≤ (m : ℝ) * Δ := by
      rw [hx_i]
      exact hsum_bound.trans hqm
    have hu_bound : |u i| ≤ (m : ℝ) * Δ := by
      simpa [x] using hx_bound
    exact (not_lt_of_ge hu_bound) hi
  obtain ⟨selected, hselected⟩ := hlargeCoeff
  -- A coefficient larger than one permits subtraction of one integral generator while
  -- keeping the remaining signed-coordinate vector in the cone.
  let zNonneg : Fin m → ℤ := rayGenerator selected
  let zNonnegR : Fin m → ℝ := fun j ↦ (zNonneg j : ℝ)
  have hzNonneg_mem : zNonnegR ∈ C := by
    obtain ⟨a, ha_pos, ha⟩ :=
      (hsame selected).exists_pos_left (hrays_ne selected) (hgeneratorCast_ne selected)
    have hscaled_mem : a • rays selected ∈ C :=
      matrix_polyhedral_cone_nonneg_smul_mem M
        (IsExtremeRayOfCone.mem (hrays_extreme selected)) ha_pos.le
    rw [ha] at hscaled_mem
    simpa [zNonnegR, zNonneg] using hscaled_mem
  have hzNonneg_data :
      (B.map (Int.castRingHom ℝ)) *ᵥ zNonnegR = 0 ∧ 0 ≤ zNonnegR :=
    mem_C_iff.1 hzNonneg_mem
  have hzNonneg_le_x : zNonnegR ≤ x := by
    intro s
    have hterm_nonneg : ∀ j : Fin q,
        0 ≤ adjustedCoeff j * (rayGenerator j s : ℝ) := by
      intro j
      have hgen_nonneg : (0 : ℝ) ≤ (rayGenerator j s : ℝ) := by
        exact_mod_cast (hgenerator_bounds j s).1
      exact mul_nonneg (hadjustedCoeff_nonneg j) hgen_nonneg
    have hselected_term_le_sum :
        adjustedCoeff selected * (rayGenerator selected s : ℝ) ≤
          ∑ j : Fin q, adjustedCoeff j * (rayGenerator j s : ℝ) := by
      exact Finset.single_le_sum
        (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ selected)
    have hz_le_selected_term :
        (rayGenerator selected s : ℝ) ≤
          adjustedCoeff selected * (rayGenerator selected s : ℝ) := by
      have hgen_nonneg : (0 : ℝ) ≤ (rayGenerator selected s : ℝ) := by
        exact_mod_cast (hgenerator_bounds selected s).1
      nlinarith
    have hx_s : x s =
        ∑ j : Fin q, adjustedCoeff j * (rayGenerator j s : ℝ) := by
      have hs_eq := congrFun hx_adjusted_sum s
      simpa [Pi.smul_apply, smul_eq_mul] using hs_eq
    rw [hx_s]
    simpa [zNonnegR, zNonneg] using hz_le_selected_term.trans hselected_term_le_sum
  have hremNonneg_mem : x - zNonnegR ∈ C := by
    apply mem_C_iff.2
    constructor
    · rw [Matrix.mulVec_sub, hx_kernel, hzNonneg_data.1, sub_zero]
    · exact sub_nonneg.mpr hzNonneg_le_x
  have hremNonneg_data : 0 ≤ x - zNonnegR :=
    mem_C_iff.1 hremNonneg_mem |>.2
  let z : Fin m → ℤ := fun j ↦ sign j * zNonneg j
  have hsign_ne : ∀ j, sign j ≠ 0 := by
    intro j
    by_cases hj : 0 ≤ u j
    · simp [sign, hj]
    · simp [sign, hj]
  have hz_ne : z ≠ 0 := by
    intro hz_zero
    apply hgenerator_ne selected
    ext j
    have hj : z j = 0 := by simpa using congrFun hz_zero j
    have hproduct : sign j * zNonneg j = 0 := by simpa [z] using hj
    exact (mul_eq_zero.mp hproduct).resolve_left (hsign_ne j)
  have hz_kernel : (fun j ↦ (z j : ℝ)) ᵥ* A_C = 0 := by
    ext j
    have hj := congrFun hzNonneg_data.1 j
    calc
      ((fun s ↦ (z s : ℝ)) ᵥ* A_C) j =
          ((B.map (Int.castRingHom ℝ)) *ᵥ zNonnegR) j := by
            rw [Matrix.vecMul, Matrix.mulVec]
            apply Finset.sum_congr rfl
            intro s hs
            simp [z, zNonnegR, B, signedTransposeMatrix, hA_Z]
            ring
      _ = 0 := hj
  -- Undoing the coordinate signs gives the required conformal kernel step and remainder.
  refine ⟨z, hz_ne, ⟨hz_kernel, ?_⟩, ?_⟩
  · intro j
    constructor
    · intro huj
      have hzj_nonneg : (0 : ℝ) ≤ (zNonneg j : ℝ) := by
        simpa [zNonnegR] using hzNonneg_data.2 j
      have hzj_eq : (z j : ℝ) = (zNonneg j : ℝ) := by
        simp [z, sign, huj]
      change 0 ≤ (z j : ℝ)
      rw [hzj_eq]
      exact hzj_nonneg
    · intro huj
      by_cases huj_nonneg : 0 ≤ u j
      · have huj_zero : u j = 0 := le_antisymm huj huj_nonneg
        have hzj_nonneg : (0 : ℝ) ≤ (zNonneg j : ℝ) := by
          simpa [zNonnegR] using hzNonneg_data.2 j
        have hremj : 0 ≤ x j - zNonnegR j := by
          simpa [Pi.sub_apply] using hremNonneg_data j
        have hremj_zero : 0 ≤ -(zNonneg j : ℝ) := by
          simpa [x, zNonnegR, huj_zero] using hremj
        have hzj_nonpos : (zNonneg j : ℝ) ≤ 0 := neg_nonneg.mp hremj_zero
        have hzj_zero : (zNonneg j : ℝ) = 0 := by
          exact le_antisymm hzj_nonpos hzj_nonneg
        simp [z, sign, huj_nonneg, hzj_zero]
      · have hzj_nonneg : (0 : ℝ) ≤ (zNonneg j : ℝ) := by
          simpa [zNonnegR] using hzNonneg_data.2 j
        have hzj_eq : (z j : ℝ) = -(zNonneg j : ℝ) := by
          simp [z, sign, huj_nonneg]
        change (z j : ℝ) ≤ 0
        rw [hzj_eq]
        exact neg_nonpos.mpr hzj_nonneg
  · constructor
    · rw [Matrix.sub_vecMul, huKernel, hz_kernel, sub_zero]
    · intro j
      constructor
      · intro huj
        have hremj : 0 ≤ x j - zNonnegR j := by
          simpa [Pi.sub_apply] using hremNonneg_data j
        have hzj_eq : (z j : ℝ) = (zNonneg j : ℝ) := by
          simp [z, sign, huj]
        simpa [x, zNonnegR, hzj_eq, abs_of_nonneg huj, Pi.sub_apply] using hremj
      · intro huj
        by_cases huj_nonneg : 0 ≤ u j
        · have huj_zero : u j = 0 := le_antisymm huj huj_nonneg
          have hzj_nonneg : (0 : ℝ) ≤ (zNonneg j : ℝ) := by
            simpa [zNonnegR] using hzNonneg_data.2 j
          have hremj : 0 ≤ x j - zNonnegR j := by
            simpa [Pi.sub_apply] using hremNonneg_data j
          have hremj_zero : 0 ≤ -(zNonneg j : ℝ) := by
            simpa [x, zNonnegR, huj_zero] using hremj
          have hzj_nonpos : (zNonneg j : ℝ) ≤ 0 := neg_nonneg.mp hremj_zero
          have hzj_zero : (zNonneg j : ℝ) = 0 := by
            exact le_antisymm hzj_nonpos hzj_nonneg
          simp [z, sign, huj_zero, hzj_zero]
        · have huj_nonpos : u j ≤ 0 := le_of_not_ge huj_nonneg
          have hremj : 0 ≤ x j - zNonnegR j := by
            simpa [Pi.sub_apply] using hremNonneg_data j
          have hzj_eq : (z j : ℝ) = -(zNonneg j : ℝ) := by
            simp [z, sign, huj_nonneg]
          simp [x, zNonnegR, hzj_eq, abs_of_nonpos huj_nonpos, Pi.sub_apply] at hremj ⊢
          linarith

end Matrix
