/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScale
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Equation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative

/-! # Sobolev norms of the covariant Laplacian

The smooth and spectral Laplacians agree on the smooth core at every real
order. Their two-step bound and the triangle inequality control the top norm
by the Laplacian and the original section.
-/

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

theorem ccTensorToHs_norm_order_congr (g : SmoothRiemannianMetric I M) {s : ℕ}
    {σ τ : ℝ} (h : σ = τ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s σ S‖ = ‖ccTensorToHs g s τ S‖ :=
  congrArg (fun a => ‖ccTensorToHs g s a S‖) h

theorem ccTensorToHs_zero_norm_eq (g : SmoothRiemannianMetric I M) {s : ℕ}
    (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s 0 S‖ = ‖SmoothCcTensor.toL2 S‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ccToHs_norm_sq]
  simp_rw [tensorSobolevWeight_zero, one_mul]
  exact tensorParseval_l2Coeff_ofCompact_sq _ _

theorem tensorScaleLaplacian_apply_ccTensorToHs (g : SmoothRiemannianMetric I M)
    {s : ℕ} (σ : ℝ) (S : SmoothCcTensor g 0 s) :
    tensorScaleLaplacian σ (ccTensorToHs g s (σ + 2) S) =
      ccTensorToHs g s σ (rawTensorConnLapSmooth g 0 s S) := by
  ext i
  rw [tensorScaleLaplacian_coeff, ccTensorToHs_coeff, ccTensorToHs_coeff, rawLap_coeff]

theorem ccTensorToHs_rawTensorConnLapSmooth_le (g : SmoothRiemannianMetric I M)
    {s : ℕ} (σ : ℝ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s σ (rawTensorConnLapSmooth g 0 s S)‖ ≤
      ‖ccTensorToHs g s (σ + 2) S‖ := by
  rw [← tensorScaleLaplacian_apply_ccTensorToHs]
  exact norm_scaleLaplacianFun_le _

theorem ccTensorToHs_add_two_norm_eq_oneMinusConnLap (g : SmoothRiemannianMetric I M)
    (s : ℕ) (σ : ℝ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s (σ + 2) S‖ =
      ‖ccTensorToHs g s σ (oneMinusConnLapSmooth g 0 s S)‖ := by
  have hsq : ‖ccTensorToHs g s (σ + 2) S‖ ^ 2 =
      ‖ccTensorToHs g s σ (oneMinusConnLapSmooth g 0 s S)‖ ^ 2 := by
    rw [ccToHs_norm_sq, ccToHs_norm_sq]
    apply tsum_congr
    intro i
    rw [oneMinus_coeff]
    unfold tensorSobolevWeight
    rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one (one_le_one_add_lambda i)), Real.rpow_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem ccTensorToHs_add_two_le (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : ℝ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s (σ + 2) S‖ ≤
      ‖ccTensorToHs g s σ (rawTensorConnLapSmooth g 0 s S)‖ + ‖ccTensorToHs g s σ S‖ := by
  rw [ccTensorToHs_add_two_norm_eq_oneMinusConnLap, oneMinusConnLapSmooth,
    ccTensorToHs_sub, add_comm]
  exact norm_sub_le _ _

theorem ccTensorToHs_norm_monotone (g : SmoothRiemannianMetric I M) {s : ℕ}
    (S : SmoothCcTensor g 0 s) :
    Monotone fun k : ℕ => ‖ccTensorToHs g s (k : ℝ) S‖ :=
  fun _ _ h => ccToHs_norm_mono g s (Nat.cast_le.mpr h) S

theorem ccTensorToHs_norm_logConvex (g : SmoothRiemannianMetric I M) {s : ℕ}
    (S : SmoothCcTensor g 0 s) (k : ℕ) :
    ‖ccTensorToHs g s ((k + 1 : ℕ) : ℝ) S‖ ^ 2 ≤
      ‖ccTensorToHs g s ((k + 2 : ℕ) : ℝ) S‖ * ‖ccTensorToHs g s (k : ℝ) S‖ := by
  have h := tensorHsInclusion_norm_sq_le (a := (k : ℝ)) (ccTensorToHs g s (k + 2 : ℝ) S)
  rw [tensorHsInclusion_ccTensorToHs, tensorHsInclusion_ccTensorToHs] at h
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
  exact h

end DifferentialGeometry.Analysis.Spectral
