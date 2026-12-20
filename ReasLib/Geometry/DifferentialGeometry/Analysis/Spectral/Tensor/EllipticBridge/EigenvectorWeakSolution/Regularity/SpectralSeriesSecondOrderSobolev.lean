/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SmoothRepresentativeUniformSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHs_eq_finset_sum_of_finite_support
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    T = ∑ i ∈ hT_fs.toFinset, T.coeff i •
      tensorHsBasisVec (I := I) (M := M)
        (g := g) (r := r) (s := s) σ i := by
  classical
  exact (TensorHs.coordinates (I := I) (g := g) (r := r) (s := s) (σ := σ)).eq_sum_of_finiteSupport
    (tensorHsBasisVec_coeff σ) T hT_fs

noncomputable def tensorHsSmoothRepr
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    SmoothCcTensor g r s :=
  ∑ i ∈ hT_fs.toFinset, T.coeff i • eigenvectorSmooth g r s i

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_eq
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    tensorHsSmoothRepr (I := I) (M := M) T hT_fs =
      ∑ i ∈ hT_fs.toFinset,
        T.coeff i •
          eigenvectorSmooth (I := I) (M := M) g r s i := rfl

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_memWtwokTwo
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k
      (tensorHsSmoothRepr (I := I) (M := M) T hT_fs) :=
  (MemWtwokTwo.finset_sum g hT_fs.toFinset (fun i _ =>
    MemWtwokTwo_smul g (T.coeff i) (tensorEigenvector_memWtwokTwo g r s i k))).1

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_toL2
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (hσ : 0 ≤ σ) (T : TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    (tensorHsSmoothRepr (I := I) (M := M) T hT_fs :
        TensorL2 r s g) =
      tensorHsToL2 (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) hσ T := by
  classical
  rw [tensorHsSmoothRepr_eq (I := I) (M := M) T hT_fs]
  conv_rhs => rw [tensorHs_eq_finset_sum_of_finite_support
    (I := I) (M := M) T hT_fs]
  rw [← SmoothCcTensor.toL2_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, SmoothCcTensor.toL2_apply,
    tensorHsToL2_tensorHsBasisVec hσ i, tensorResolventHilbertEigenbasisSigma_apply]
  exact congrArg (T.coeff i • ·) (eigenvectorSmooth_toL2 g r s i)

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_wtwokTwoNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {σ : ℝ} (T : TensorHs (I := I) (M := M) g r s σ)
        (hT_fs : (Function.support T.coeff).Finite),
        wtwokTwoNorm (I := I) (M := M) g k
            (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)
          ≤ ENNReal.ofReal C *
              ENNReal.ofReal (∑ i ∈ hT_fs.toFinset,
                |T.coeff i| * (i.fst.val)⁻¹ ^ k) := by
  classical
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    eigenvectorSmooth_wtwokTwoNorm_le_uniform
      (I := I) (M := M) g r s k
  refine ⟨C, hC_nn, ?_⟩
  intro σ T hT_fs
  refine (MemWtwokTwo.finset_sum g hT_fs.toFinset (fun i _ =>
    MemWtwokTwo_smul g (T.coeff i) (tensorEigenvector_memWtwokTwo g r s i k))).2.trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (inv_pos.mpr i.fst.val_pos).le k)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [wtwokTwoNorm_smul g _ (tensorEigenvector_memWtwokTwo g r s i k),
    Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm,
    ← ENNReal.ofReal_mul hC_nn]
  exact mul_le_mul_right (hC_bound i) _

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
