/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import ReasLib.Analysis.SpecialFunctions.Gaussian.Normalization
import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv

noncomputable section

open Matrix Real
open scoped MatrixOrder RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section PositiveDefinite

variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev matrixCLM (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
def spdSqrtEquiv (A : Matrix n n ℝ) (hA : A.PosDef) :
    EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
  let S := CFC.sqrt A
  let hS : S.PosDef := hA.isStrictlyPositive.sqrt.posDef
  let L := matrixCLM S
  have hunit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hinj : Function.Injective L := by
    intro x y hxy
    apply WithLp.ofLp_injective
    apply Matrix.mulVec_injective_of_isUnit hunit
    simpa only [L, matrixCLM, Matrix.ofLp_toEuclideanCLM] using
      congrArg WithLp.ofLp hxy
  ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr
      (L.toLinearMap.surjective_of_injective hinj))

@[simp]
theorem spdSqrtEquiv_apply (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : EuclideanSpace ℝ n) :
    spdSqrtEquiv A hA x =
      matrixCLM (CFC.sqrt A) x := by
  rfl

theorem spdSqrt_comp (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : EuclideanSpace ℝ n) :
    spdSqrtEquiv A hA (spdSqrtEquiv A hA x) =
      matrixCLM A x := by
  simp only [spdSqrtEquiv_apply]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

theorem spdSqrt_selfAdj (A : Matrix n n ℝ) (hA : A.PosDef) :
    IsSelfAdjoint
      (spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := by
  have heq :
      (spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
        matrixCLM (CFC.sqrt A) := by
    apply ContinuousLinearMap.ext
    intro x
    exact spdSqrtEquiv_apply A hA x
  rw [heq]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  rw [show
    (matrixCLM (CFC.sqrt A) :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toEuclideanLin (CFC.sqrt A) from
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (CFC.sqrt A)]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (CFC.sqrt_nonneg A).isSelfAdjoint.isHermitian
theorem spdSqrt_norm_sq (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : EuclideanSpace ℝ n) :
    ‖spdSqrtEquiv A hA x‖ ^ 2 =
      inner ℝ x (matrixCLM A x) := by
  calc
    ‖spdSqrtEquiv A hA x‖ ^ 2 =
        inner ℝ (spdSqrtEquiv A hA x) (spdSqrtEquiv A hA x) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (spdSqrtEquiv A hA (spdSqrtEquiv A hA x)) :=
      (spdSqrt_selfAdj A hA).isSymmetric x (spdSqrtEquiv A hA x)
    _ = inner ℝ x (matrixCLM A x) := by
      rw [spdSqrt_comp]

theorem spdSqrt_det (A : Matrix n n ℝ) (hA : A.PosDef) :
    LinearMap.det
        ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
          EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
      Real.sqrt A.det := by
  let b := (EuclideanSpace.basisFun n ℝ).toBasis
  have hlin :
      ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toLin b b (CFC.sqrt A) := by
    apply LinearMap.ext
    intro x
    change spdSqrtEquiv A hA x = Matrix.toLin b b (CFC.sqrt A) x
    rw [spdSqrtEquiv_apply]
    rfl
  calc
    LinearMap.det
        ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
          EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        (LinearMap.toMatrix b b
          ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ]
            EuclideanSpace ℝ n) : EuclideanSpace ℝ n →ₗ[ℝ]
              EuclideanSpace ℝ n)).det :=
      (LinearMap.det_toMatrix b _).symm
    _ = (CFC.sqrt A).det := by rw [hlin, LinearMap.toMatrix_toLin]
    _ = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt

open MeasureTheory in
/-- The determinant density normalizes every positive-definite Gaussian, for all scales. -/
theorem gaussSPD_volume (A : Matrix n n ℝ) (hA : A.PosDef) :
    IsGaussianVolume
      (ENNReal.ofReal (Real.sqrt A.det) • (volume : Measure (EuclideanSpace ℝ n)))
      (Fintype.card n / 2 : ℝ) (fun x => inner ℝ x (matrixCLM A x)) := by
  have hp := Measure.measurePreserving_det_smul_addHaar volume (spdSqrtEquiv A hA)
  erw [spdSqrt_det A hA, abs_of_nonneg (Real.sqrt_nonneg _)] at hp
  have h := (IsGaussianVolume.norm_sq (EuclideanSpace ℝ n)).comp hp
    (spdSqrtEquiv A hA).toHomeomorph.measurableEmbedding
  simpa only [finrank_euclideanSpace, Function.comp_def, spdSqrt_norm_sq] using h

theorem gaussSPD_int (A : Matrix n n ℝ) (hA : A.PosDef) :
    ∫ x : EuclideanSpace ℝ n,
        Real.exp (-inner ℝ x (matrixCLM A x)) =
      (Real.sqrt A.det)⁻¹ *
        (Real.pi : ℝ) ^ (Fintype.card n / 2 : ℝ) := by
  have h := (gaussSPD_volume A hA).integral_exp_eq one_pos
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (sqrt_nonneg _),
    smul_eq_mul, div_one] at h
  rw [← h, inv_mul_cancel_left₀ (sqrt_pos.mpr hA.det_pos).ne']
  simp only [neg_mul, one_mul]

open MeasureTheory in
/-- Density form of the normalized Gaussian, including the determinant of the metric. -/
theorem gaussSPD_lintegral (A : Matrix n n ℝ) (hA : A.PosDef) :
    ∫⁻ x : EuclideanSpace ℝ n, ENNReal.ofReal
      (((Real.pi : ℝ) ^ (Fintype.card n / 2 : ℝ))⁻¹ * Real.sqrt A.det *
        Real.exp (-inner ℝ x (matrixCLM A x))) = 1 := by
  have he := (gaussSPD_volume A hA).lintegral_normalized one_pos
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    div_one] at he
  refine Eq.trans (lintegral_congr fun x ↦ ?_) he
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), neg_one_mul, mul_left_comm,
    mul_assoc]

theorem spdSqrt_apply_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMax : ℝ} (hMax : 0 ≤ ellMax)
    (hupper : ∀ x : EuclideanSpace ℝ n,
      inner ℝ x (matrixCLM A x) ≤ ellMax * ‖x‖ ^ 2)
    (x : EuclideanSpace ℝ n) :
    ‖spdSqrtEquiv A hA x‖ ≤ √ellMax * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)),
    spdSqrt_norm_sq, mul_pow, Real.sq_sqrt hMax]
  exact hupper x

theorem spdSqrt_norm_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMax : ℝ} (hMax : 0 ≤ ellMax)
    (hupper : ∀ x : EuclideanSpace ℝ n,
      inner ℝ x (matrixCLM A x) ≤ ellMax * ‖x‖ ^ 2) :
    ‖(spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ ≤
      √ellMax := by
  exact ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg ellMax)
    (spdSqrt_apply_le A hA hMax hupper)

theorem spdSqrt_symm_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMin : ℝ} (hMin : 0 < ellMin)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      ellMin * ‖x‖ ^ 2 ≤ inner ℝ x (matrixCLM A x))
    (y : EuclideanSpace ℝ n) :
    ‖(spdSqrtEquiv A hA).symm y‖ ≤ (√ellMin)⁻¹ * ‖y‖ := by
  have hsq := hlower ((spdSqrtEquiv A hA).symm y)
  rw [← spdSqrt_norm_sq A hA,
    ContinuousLinearEquiv.apply_symm_apply] at hsq
  rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hMin)]
  have hsqrt :
      √ellMin * ‖(spdSqrtEquiv A hA).symm y‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀
      (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      mul_pow, Real.sq_sqrt hMin.le]
    exact hsq
  simpa [mul_comm] using hsqrt

theorem spdSqrt_inv_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMin : ℝ} (hMin : 0 < ellMin)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      ellMin * ‖x‖ ^ 2 ≤ inner ℝ x (matrixCLM A x)) :
    ‖((spdSqrtEquiv A hA).symm :
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ ≤ (√ellMin)⁻¹ := by
  exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sqrt_nonneg ellMin))
    (spdSqrt_symm_le A hA hMin hlower)

end PositiveDefinite

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry
