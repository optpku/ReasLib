/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.ConnectionLaplacian

/-! # Iterated shifted Laplacians in the tensor Sobolev scale

Splitting the spectral weight between the two entries realizes the
integer-order inner product as an L² pairing. Shifting both indices then
yields the mixed estimates for odd Sobolev orders.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

/-- Shifting the integer Sobolev index by twice the number of iterations
amounts to applying the corresponding power of the shifted Laplacian. -/
theorem ccTensorToHs_add_two_mul_norm_eq_oneMinusIter
    (g : SmoothRiemannianMetric I M) {s : ℕ} (j p : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s ((j + 2 * p : ℕ) : ℝ) S‖ =
      ‖ccTensorToHs g s (j : ℝ) (oneMinusConnLapSmoothIter g 0 s p S)‖ := by
  induction p generalizing j with
  | zero => simp [oneMinusConnLapSmoothIter_zero]
  | succ p ih =>
    rw [oneMinusConnLapSmoothIter_succ, ← ccTensorToHs_add_two_norm_eq_oneMinusConnLap,
      show j + 2 * (p + 1) = (j + 2) + 2 * p by omega, ih (j + 2),
      Nat.cast_add, Nat.cast_ofNat]


theorem ccTensorToHs_inner_split (g : SmoothRiemannianMetric I M) {s : ℕ}
    (a b : ℕ) (S T : SmoothCcTensor g 0 s) :
    ⟪ccTensorToHs g s ((a + b : ℕ) : ℝ) S, ccTensorToHs g s ((a + b : ℕ) : ℝ) T⟫_ℝ =
      tensorL2Inner g 0 s (oneMinusConnLapSmoothIter g 0 s b S).toFun
        (oneMinusConnLapSmoothIter g 0 s a T).toFun := by
  rw [TensorHs.inner_def, tensorL2Inner_eq_tsum_l2Coeff_cross]
  refine tsum_congr fun i => ?_
  rw [ccTensorToHs_coeff, ccTensorToHs_coeff, oneMinusIter_coeff,
    oneMinusIter_coeff, tensorSobolevWeight, Real.rpow_natCast, pow_add]
  ring

theorem ccTensorToHs_inner_one (g : SmoothRiemannianMetric I M) {s : ℕ}
    (S T : SmoothCcTensor g 0 s) :
    ⟪ccTensorToHs g s 1 S, ccTensorToHs g s 1 T⟫_ℝ =
      tensorL2Inner g 0 s (oneMinusConnLapSmooth g 0 s S).toFun T.toFun := by
  have h := ccTensorToHs_inner_split g 0 1 S T
  rw [zero_add, Nat.cast_one, oneMinusConnLapSmoothIter_succ,
    oneMinusConnLapSmoothIter_zero, oneMinusConnLapSmoothIter_zero] at h
  exact h

theorem cc_h1_jet_sq (g : SmoothRiemannianMetric I M) {s : ℕ} (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s 1 S‖ ^ 2 = ‖S‖ ^ 2 + ‖covGrad g 0 s S‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ccTensorToHs_inner_one,
    oneMinusConnLapSmooth_l2Inner_eq_add_covGrad, ← SmoothCcTensor.inner_def,
    ← SmoothCcTensor.inner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem ccTensorToHs_even_norm_eq_toL2_iter (g : SmoothRiemannianMetric I M)
    {s : ℕ} (p : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s ((2 * p : ℕ) : ℝ) S‖ =
      ‖SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter g 0 s p S)‖ := by
  have h := ccTensorToHs_add_two_mul_norm_eq_oneMinusIter g 0 p S
  rw [zero_add, Nat.cast_zero, ccTensorToHs_zero_norm_eq] at h
  exact h

theorem ccTensorToHs_odd_norm_sq_eq_toL2_iter_add_covGrad (g : SmoothRiemannianMetric I M)
    {s : ℕ} (p : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s ((2 * p + 1 : ℕ) : ℝ) S‖ ^ 2 =
      ‖SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter g 0 s p S)‖ ^ 2 +
        ‖SmoothCcTensor.toL2 (covGrad g 0 s (oneMinusConnLapSmoothIter g 0 s p S))‖ ^ 2 := by
  rw [add_comm (2 * p), ccTensorToHs_add_two_mul_norm_eq_oneMinusIter, Nat.cast_one,
    cc_h1_jet_sq, SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2]

theorem ccTensorToHs_odd_pair_le (g : SmoothRiemannianMetric I M) {s : ℕ}
    (p q : ℕ) (S T : SmoothCcTensor g 0 s) :
    |tensorL2Inner g 0 s
        (oneMinusConnLapSmooth g 0 s (oneMinusConnLapSmoothIter g 0 s p S)).toFun
        (oneMinusConnLapSmoothIter g 0 s q T).toFun| ≤
      ‖ccTensorToHs g s ((1 + 2 * p : ℕ) : ℝ) S‖ *
        ‖ccTensorToHs g s ((1 + 2 * q : ℕ) : ℝ) T‖ := by
  rw [ccTensorToHs_add_two_mul_norm_eq_oneMinusIter, ccTensorToHs_add_two_mul_norm_eq_oneMinusIter,
    Nat.cast_one, ← ccTensorToHs_inner_one]
  exact abs_real_inner_le_norm _ _

end DifferentialGeometry.Analysis.Spectral
