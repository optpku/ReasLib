/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates
import ReasLib.Topology.DenseRange.Pointwise
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem oneMinusConnLapSmooth_toL2_inner_eq_h1
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (hint : LoweringIntertwiner (I := I) (M := M) g s)
    (T v : SmoothCcTensor g 0 s) :
    ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
          TensorL2 0 s g),
        (v : TensorL2 0 s g)⟫_ℝ =
      ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩,
        smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨v⟩⟫_ℝ := by
  have h_rhs :
      ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩,
          smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨v⟩⟫_ℝ =
        ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ +
          ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g 0 s T v x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [smoothToTensorH1Compl_apply, smoothToTensorH1Compl_apply,
      UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def,
      tensorH1Inner_def]
    rw [show tensorL2Inner (I := I) (M := M) g 0 s
            (⟨T⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun
            (⟨v⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun =
          ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ by
        rw [UniformSpace.Completion.inner_coe]
        exact (SmoothCcTensor.inner_def _ _).symm]
  rw [h_rhs]
  have h_dir :
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g 0 s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s T).toFun
          (covGrad (I := I) (M := M) g 0 s v).toFun :=
    (tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
      (I := I) (M := M) g 0 s T v).symm
  have h_green :
      tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s T).toFun
          (covGrad (I := I) (M := M) g 0 s v).toFun =
        - tensorL2Inner (I := I) (M := M) g 0 s
            (rawTensorConnLapSmooth (I := I) g 0 s T).toFun v.toFun :=
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap
      (I := I) (M := M) g s hint T v
  have h_lhs :
      ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
            TensorL2 0 s g),
          (v : TensorL2 0 s g)⟫_ℝ =
        tensorL2Inner (I := I) (M := M) g 0 s
            (oneMinusConnLapSmooth (I := I) g 0 s T).toFun v.toFun := by
    rw [UniformSpace.Completion.inner_coe]
    exact SmoothCcTensor.inner_def _ _
  have h_l2_Tv :
      ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ =
        tensorL2Inner (I := I) (M := M) g 0 s T.toFun v.toFun := by
    rw [UniformSpace.Completion.inner_coe]
    exact SmoothCcTensor.inner_def _ _
  have h_split :
      tensorL2Inner (I := I) (M := M) g 0 s
          (oneMinusConnLapSmooth (I := I) g 0 s T).toFun v.toFun =
        tensorL2Inner (I := I) (M := M) g 0 s T.toFun v.toFun -
          tensorL2Inner (I := I) (M := M) g 0 s
            (rawTensorConnLapSmooth (I := I) g 0 s T).toFun v.toFun := by
    have h_coe :
        ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
              TensorL2 0 s g),
            (v : TensorL2 0 s g)⟫_ℝ =
          ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ -
            ⟪((rawTensorConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
                TensorL2 0 s g),
              (v : TensorL2 0 s g)⟫_ℝ := by
      rw [show (oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) =
            T - rawTensorConnLapSmooth (I := I) g 0 s T from rfl,
        UniformSpace.Completion.coe_sub, inner_sub_left]
    rw [← h_lhs, h_coe]
    rw [show ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ =
          tensorL2Inner (I := I) (M := M) g 0 s T.toFun v.toFun by
        rw [UniformSpace.Completion.inner_coe]; exact SmoothCcTensor.inner_def _ _]
    rw [show ⟪((rawTensorConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
            TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ =
          tensorL2Inner (I := I) (M := M) g 0 s
            (rawTensorConnLapSmooth (I := I) g 0 s T).toFun v.toFun by
        rw [UniformSpace.Completion.inner_coe]; exact SmoothCcTensor.inner_def _ _]
  rw [h_lhs, h_split, h_l2_Tv, h_dir, h_green]
  ring

theorem inner_smoothToTensorH1Compl_eq_l2_oneMinusConnLap_of_green
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (hint : LoweringIntertwiner (I := I) (M := M) g s)
    (T : SmoothCcTensor g 0 s) (w : TensorH1Compl g 0 s) :
    ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩, w⟫_ℝ =
      ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
          TensorL2 0 s g),
        TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s w⟫_ℝ := by
  have hd : DenseRange (smoothToTensorH1Compl (I := I) (M := M) g 0 s) :=
    UniformSpace.Completion.denseRange_coe
  refine hd.eq (f := fun v => ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩, v⟫_ℝ)
    (g := fun v => ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
      TensorL2 0 s g), TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s v⟫_ℝ)
    ?_ (continuous_const.inner continuous_id)
    (continuous_const.inner (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s).continuous) w
  rintro ⟨V⟩
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  exact (oneMinusConnLapSmooth_toL2_inner_eq_h1 (I := I) (M := M) g s hint T V).symm

theorem TensorH1ComplToTensorL2_injective_of_green
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (hint : LoweringIntertwiner (I := I) (M := M) g s) :
    Function.Injective (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hd : DenseRange (smoothToTensorH1Compl (I := I) (M := M) g 0 s) :=
    UniformSpace.Completion.denseRange_coe
  refine hd.eq_zero_of_inner_right ℝ ?_
  rintro ⟨V⟩
  rw [inner_smoothToTensorH1Compl_eq_l2_oneMinusConnLap_of_green
    (I := I) (M := M) g s hint V w, hw, inner_zero_right]

theorem TensorH1ComplToTensorL2_injective_two
    (g : SmoothRiemannianMetric I M) :
    Function.Injective (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 2) :=
  TensorH1ComplToTensorL2_injective_of_green (I := I) (M := M) g 2
    (loweringIntertwiner_two (I := I) (M := M) g)

theorem TensorH1ComplToTensorL2_injective_three
    (g : SmoothRiemannianMetric I M) :
    Function.Injective (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 3) :=
  TensorH1ComplToTensorL2_injective_of_green (I := I) (M := M) g 3
    (loweringIntertwiner_three (I := I) (M := M) g)

theorem smoothEigen_h1_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    smoothToTensorH1Compl (I := I) (M := M) g 0 s
        ⟨eigenvectorSmooth (I := I) (M := M) g 0 s i⟩ =
      (i.fst.val)⁻¹ •
        eigenvectorResolvent (I := I) (M := M) g 0 s i := by
  apply TensorH1ComplToTensorL2_injective_of_green (I := I) (M := M) g s
    (loweringIntertwiner (I := I) (M := M) g s)
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  change (eigenvectorSmooth (I := I) (M := M) g 0 s i :
        TensorL2 0 s g) =
      TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s
        ((i.fst.val)⁻¹ •
          eigenvectorResolvent (I := I) (M := M) g 0 s i)
  rw [eigenvectorSmooth_toL2 (I := I) (M := M) g 0 s i,
    map_smul]
  exact eigenvector_eq_resolvent_smul (I := I) (M := M) g 0 s i

omit [BoundarylessManifold I M] in
theorem eigenvectorSmooth_eq_basis
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : Parabolic.TensorHeatEquation.TensorEigenIdx g r s) :
    (eigenvectorSmooth g r s i : TensorL2 r s g) =
      tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g r s) i := by
  rw [tensorResolventHilbertEigenbasisSigma_apply, eigenvectorSmooth_toL2]

omit [BoundarylessManifold I M] in
theorem tensorL2Coeff_eigenvectorSmooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    [DecidableEq (Parabolic.TensorHeatEquation.TensorEigenIdx g r s)]
    (i j : Parabolic.TensorHeatEquation.TensorEigenIdx g r s) :
    tensorL2Coeff (tensorResolventL2_isCompactOperator g r s)
      (eigenvectorSmooth g r s j : TensorL2 r s g) i = if i = j then 1 else 0 := by
  rw [tensorL2Coeff_eq_inner, eigenvectorSmooth_eq_basis]
  exact orthonormal_iff_ite.mp
    (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g r s)).orthonormal i j

omit [BoundarylessManifold I M] in
/-- Coordinates of a finite sum of smooth eigenvectors in any tensor rank. -/
theorem tensorL2Coeff_sum_eigenvectorSmooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    [DecidableEq (Parabolic.TensorHeatEquation.TensorEigenIdx g r s)]
    (F : Finset (Parabolic.TensorHeatEquation.TensorEigenIdx g r s))
    (c : Parabolic.TensorHeatEquation.TensorEigenIdx g r s → ℝ)
    (i : Parabolic.TensorHeatEquation.TensorEigenIdx g r s) :
    tensorL2Coeff (tensorResolventL2_isCompactOperator g r s)
      (SmoothCcTensor.toL2 (∑ j ∈ F, c j • eigenvectorSmooth g r s j)) i =
      if i ∈ F then c i else 0 := by
  rw [map_sum, tensorL2Coeff_eq_inner, inner_sum]
  simp_rw [map_smul, inner_smul_right, ← tensorL2Coeff_eq_inner,
    SmoothCcTensor.toL2_apply, tensorL2Coeff_eigenvectorSmooth]
  simp

theorem oneMinus_coeff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 s))
    (T : SmoothCcTensor g 0 s)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 s T)) i =
      (1 + Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda
          (I := I) (M := M) i) *
        tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i := by
  rw [tensorL2Coeff_eq_inner, tensorL2Coeff_eq_inner, ← eigenvectorSmooth_eq_basis,
    SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply]
  rw [real_inner_comm
    ((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
      TensorL2 0 s g)
    (eigenvectorSmooth (I := I) (M := M) g 0 s i : TensorL2 0 s g),
    oneMinusConnLapSmooth_toL2_inner_eq_h1 (I := I) (M := M) g s
      (loweringIntertwiner (I := I) (M := M) g s) T
      (eigenvectorSmooth (I := I) (M := M) g 0 s i)]
  rw [smoothEigen_h1_eq (I := I) (M := M) g s i,
    inner_smul_right]
  rw [real_inner_comm
    (eigenvectorResolvent (I := I) (M := M) g 0 s i)
    (smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩),
    eigenvectorSmooth_weak_eigen (I := I) (M := M) g 0 s i ⟨T⟩]
  rw [show ((⟨T⟩ : SmoothCcTensorH1 g 0 s).toCcTensor : TensorL2 0 s g) =
        (T : TensorL2 0 s g) from rfl,
    real_inner_comm
      (eigenvectorSmooth (I := I) (M := M) g 0 s i : TensorL2 0 s g)
      (T : TensorL2 0 s g),
    i.fst.one_add_laplacianEigenvalue_eq_inv_val]

theorem rawLap_coeff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 s))
    (T : SmoothCcTensor g 0 s)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (rawTensorConnLapSmooth (I := I) g 0 s T)) i =
      (- Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda
          (I := I) (M := M) i) *
        tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i := by
  have h_split :
      rawTensorConnLapSmooth (I := I) g 0 s T =
        T - oneMinusConnLapSmooth (I := I) g 0 s T := by
    rw [show oneMinusConnLapSmooth (I := I) g 0 s T =
          T - rawTensorConnLapSmooth (I := I) g 0 s T from rfl]
    abel
  rw [h_split, map_sub, tensorL2Coeff_eq_inner, inner_sub_right,
    ← tensorL2Coeff_eq_inner, ← tensorL2Coeff_eq_inner,
    oneMinus_coeff (I := I) (M := M) g s h_compact T i]
  ring

/-- Every smooth covariant eigenmode satisfies the rough Laplace equation. -/
theorem rawTensorConnLapSmooth_eigenvectorSmooth
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (i : Parabolic.TensorHeatEquation.TensorEigenIdx g 0 s) :
    rawTensorConnLapSmooth g 0 s (eigenvectorSmooth g 0 s i) =
      (-TensorEigenIdx.lambda i) • eigenvectorSmooth g 0 s i := by
  classical
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  let hc := tensorResolventL2_isCompactOperator g 0 s
  apply (tensorResolventHilbertEigenbasisSigma hc).repr.injective
  ext j
  change tensorL2Coeff hc _ j = tensorL2Coeff hc _ j
  rw [rawLap_coeff, map_smul, tensorL2Coeff_smul, SmoothCcTensor.toL2_apply,
    tensorL2Coeff_eigenvectorSmooth]
  by_cases h : j = i <;> simp [h]

theorem oneMinusIter_coeff
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator
      (tensorResolventL2 g₀ 0 s))
    (S : SmoothCcTensor g₀ 0 s)
    (m : Parabolic.TensorHeatEquation.TensorEigenIdx
      g₀ 0 s) (k : ℕ) :
    tensorL2Coeff h_compact
        (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter g₀ 0 s k S)) m =
      (1 + TensorEigenIdx.lambda
          m) ^ k *
        tensorL2Coeff h_compact (SmoothCcTensor.toL2 S) m := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oneMinusConnLapSmoothIter_succ,
        oneMinus_coeff g₀ s h_compact
          (oneMinusConnLapSmoothIter g₀ 0 s k S) m,
        ih, pow_succ]
      ring

theorem rawIter_coeff
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator
      (tensorResolventL2 g₀ 0 s))
    (S : SmoothCcTensor g₀ 0 s)
    (m : Parabolic.TensorHeatEquation.TensorEigenIdx
      g₀ 0 s) (i : ℕ) :
    tensorL2Coeff h_compact
        (SmoothCcTensor.toL2 (rawTensorConnLapIter g₀ 0 s i S)) m =
      (-TensorEigenIdx.lambda
          m) ^ i *
        tensorL2Coeff h_compact (SmoothCcTensor.toL2 S) m := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [rawTensorConnLapIter_succ,
        rawLap_coeff g₀ s h_compact
          (rawTensorConnLapIter g₀ 0 s i S) m,
        ih, pow_succ]
      ring

end Spectral
end Analysis
end DifferentialGeometry

end
