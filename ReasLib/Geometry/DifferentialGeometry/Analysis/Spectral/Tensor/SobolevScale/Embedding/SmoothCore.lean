/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

/-! # Smooth covariant tensors in the spectral Sobolev scale

Repeated application of `1 − Δ` controls all polynomially weighted coefficients.
This gives a linear embedding for each real Sobolev exponent. The image contains
every finite combination of eigenmodes, including at negative exponents.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem ccWeight_even
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ) (S : SmoothCcTensor g₀ 0 s)
    (h_compact : IsCompactOperator
      (tensorResolventL2 g₀ 0 s)) :
    Summable (fun m : Parabolic.TensorHeatEquation.TensorEigenIdx
        g₀ 0 s =>
      tensorSobolevWeight m ((2 * k : ℕ) : ℝ) *
        (tensorL2Coeff h_compact (SmoothCcTensor.toL2 S) m) ^ 2) := by
  classical
  have hterm :
      (fun m : Parabolic.TensorHeatEquation.TensorEigenIdx
          g₀ 0 s =>
        tensorSobolevWeight m ((2 * k : ℕ) : ℝ) *
          (tensorL2Coeff h_compact (SmoothCcTensor.toL2 S) m) ^ 2) =
        fun m => (tensorL2Coeff h_compact
          (SmoothCcTensor.toL2
            (oneMinusConnLapSmoothIter g₀ 0 s k S)) m) ^ 2 := by
    funext m
    rw [oneMinusIter_coeff g₀ s h_compact S m k, mul_pow]
    congr 1
    unfold tensorSobolevWeight
    rw [Real.rpow_natCast, mul_comm 2 k, pow_mul, sq]
  rw [hterm]
  exact tensorL2Coeff_summable_sq h_compact
    (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter g₀ 0 s k S))

private theorem ccWeight_sum
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) (S : SmoothCcTensor g₀ 0 s)
    (h_compact : IsCompactOperator
      (tensorResolventL2 g₀ 0 s)) :
    Summable (fun m : Parabolic.TensorHeatEquation.TensorEigenIdx
        g₀ 0 s =>
      tensorSobolevWeight m σ *
        (tensorL2Coeff h_compact (SmoothCcTensor.toL2 S) m) ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (σ / 2)
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by
    have : σ / 2 ≤ (k : ℝ) := hk
    push_cast
    linarith
  exact summable_tensorSobolevWeight_of_even

    (fun m => tensorL2Coeff h_compact (SmoothCcTensor.toL2 S) m)
    hσk (ccWeight_even g₀ s k S h_compact)

/-- Spectral realization of a smooth tensor of type (0,s) in the Sobolev scale. -/
def ccTensorToHs (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s) :
    TensorHs g₀ 0 s σ where
  coeff m := tensorL2Coeff
    (tensorResolventL2_isCompactOperator g₀ 0 s)
    (SmoothCcTensor.toL2 S) m
  weighted_summable := ccWeight_sum g₀ s σ S
    (tensorResolventL2_isCompactOperator g₀ 0 s)

@[simp] theorem ccTensorToHs_coeff
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s)
    (m : Parabolic.TensorHeatEquation.TensorEigenIdx
      g₀ 0 s) :
    (ccTensorToHs g₀ s σ S).coeff m =
      tensorL2Coeff
        (tensorResolventL2_isCompactOperator g₀ 0 s)
      (SmoothCcTensor.toL2 S) m :=
  rfl

@[simp] theorem ccTensorToHs_add
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (sigma : ℝ)
    (S T : SmoothCcTensor g₀ 0 s) :
    ccTensorToHs g₀ s sigma (S + T) =
      ccTensorToHs g₀ s sigma S +
        ccTensorToHs g₀ s sigma T := by
  refine TensorHs.ext ?_
  funext m
  rw [TensorHs.add_coeff]
  simp only [ccTensorToHs_coeff]
  rw [show SmoothCcTensor.toL2 (S + T) =
      SmoothCcTensor.toL2 S + SmoothCcTensor.toL2 T from map_add _ _ _,
    tensorL2Coeff_add]

@[simp] theorem ccTensorToHs_smul
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (sigma c : ℝ)
    (S : SmoothCcTensor g₀ 0 s) :
    ccTensorToHs g₀ s sigma (c • S) =
      c • ccTensorToHs g₀ s sigma S := by
  refine TensorHs.ext ?_
  funext m
  rw [TensorHs.smul_coeff]
  simp only [ccTensorToHs_coeff]
  rw [show SmoothCcTensor.toL2 (c • S) = c • SmoothCcTensor.toL2 S from map_smul _ _ _,
    tensorL2Coeff_smul]

noncomputable def ccToHsLin
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    SmoothCcTensor g 0 s →ₗ[ℝ] TensorHs g 0 s σ where
  toFun := ccTensorToHs g s σ
  map_add' := ccTensorToHs_add g s σ
  map_smul' := ccTensorToHs_smul g s σ

@[simp] theorem ccToHsLin_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g 0 s) :
    ccToHsLin g s σ S =
      ccTensorToHs g s σ S :=
  rfl

@[simp] theorem ccTensorToHs_zero (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    ccTensorToHs g s σ 0 = 0 := (ccToHsLin g s σ).map_zero

@[simp] theorem ccTensorToHs_neg (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g 0 s) :
    ccTensorToHs g s σ (-S) = -ccTensorToHs g s σ S := (ccToHsLin g s σ).map_neg S

@[simp] theorem ccTensorToHs_sub (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S T : SmoothCcTensor g 0 s) :
    ccTensorToHs g s σ (S - T) = ccTensorToHs g s σ S - ccTensorToHs g s σ T :=
  (ccToHsLin g s σ).map_sub S T

theorem norm_ccTensorToHs_zero_le (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    {R : ℝ} (hR : 0 ≤ R) : ‖ccTensorToHs g s σ 0‖ ≤ R := by
  rw [ccTensorToHs_zero, norm_zero]
  exact hR

theorem tensorHsInclusion_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {τ σ : ℝ} (h : τ ≤ σ) (S : SmoothCcTensor g 0 s) :
    tensorHsInclusion h (ccTensorToHs g s σ S) =
      ccTensorToHs g s τ S := by
  ext i
  rw [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff, ccTensorToHs_coeff]

omit [BoundarylessManifold I M] in
theorem tensorL2Inner_eq_tsum_l2Coeff_cross
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (A B : SmoothCcTensor g₀ 0 s) :
    tensorL2Inner g₀ 0 s A.toFun B.toFun =
      ∑' i : Parabolic.TensorHeatEquation.TensorEigenIdx
          g₀ 0 s,
        tensorL2Coeff
            (tensorResolventL2_isCompactOperator g₀ 0 s)
            (SmoothCcTensor.toL2 A) i *
          tensorL2Coeff
            (tensorResolventL2_isCompactOperator g₀ 0 s)
            (SmoothCcTensor.toL2 B) i := by
  let b := tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g₀ 0 s)
  rw [← SmoothCcTensor.inner_def, ← SmoothCcTensor.inner_toL2,
    ← b.tsum_inner_mul_inner (SmoothCcTensor.toL2 A) (SmoothCcTensor.toL2 B)]
  refine tsum_congr fun i => ?_
  rw [tensorL2Coeff_eq_inner, tensorL2Coeff_eq_inner, real_inner_comm (b i)]

theorem ccToHs_norm_sq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s) :
    ‖ccTensorToHs g₀ s σ S‖ ^ 2 =
      ∑' m : Parabolic.TensorHeatEquation.TensorEigenIdx
          g₀ 0 s,
        tensorSobolevWeight m σ *
          (tensorL2Coeff
            (tensorResolventL2_isCompactOperator g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2 := by
  rw [TensorHs.norm_sq_eq_tsum]
  exact tsum_congr (fun m => by rw [ccTensorToHs_coeff])

theorem cc_partial_le_norm
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s)
    (F : Finset
      (Parabolic.TensorHeatEquation.TensorEigenIdx
        g₀ 0 s)) :
    (∑ m ∈ F,
        tensorSobolevWeight m σ *
          (tensorL2Coeff
            (tensorResolventL2_isCompactOperator g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2) ≤
      ‖ccTensorToHs g₀ s σ S‖ ^ 2 := by
  rw [ccToHs_norm_sq]
  exact (ccTensorToHs g₀ s σ S).weighted_summable.sum_le_tsum F
    (fun m _ => mul_nonneg (tensorSobolevWeight_nonneg m σ)
      (sq_nonneg _))

theorem ccToHs_norm_mono
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) {σ τ : ℝ} (hστ : σ ≤ τ)
    (S : SmoothCcTensor g₀ 0 s) :
    ‖ccTensorToHs g₀ s σ S‖ ≤
      ‖ccTensorToHs g₀ s τ S‖ := by
  rw [← tensorHsInclusion_ccTensorToHs g₀ s hστ]
  exact tensorHsInclusion_norm_le hστ _

theorem ccToHs_eigen
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (i : Parabolic.TensorHeatEquation.TensorEigenIdx
      g 0 s) :
    ccTensorToHs g s σ
        (eigenvectorSmooth g 0 s i) =
      tensorHsBasisVec
        (g := g) (r := 0) (s := s) σ i := by
  classical
  apply TensorHs.ext
  funext j
  rw [ccTensorToHs_coeff, SmoothCcTensor.toL2_apply, tensorL2Coeff_eigenvectorSmooth,
    tensorHsBasisVec_coeff]

theorem ccToHs_sum_eigen_norm_sq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (F : Finset (Parabolic.TensorHeatEquation.TensorEigenIdx g 0 s))
    (c : Parabolic.TensorHeatEquation.TensorEigenIdx g 0 s → ℝ) :
    ‖ccTensorToHs g s σ (∑ i ∈ F, c i • eigenvectorSmooth g 0 s i)‖ ^ 2 =
      ∑ i ∈ F, tensorSobolevWeight i σ * c i ^ 2 := by
  classical
  rw [ccToHs_norm_sq]
  simp_rw [tensorL2Coeff_sum_eigenvectorSmooth]
  rw [tsum_eq_sum (s := F) ?_]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp [hi]

/-- Smooth tensor fields are dense at every real Sobolev order. -/
theorem ccTensorToHs_denseRange (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    DenseRange (ccTensorToHs g s σ) := by
  classical
  refine (tensorHsFiniteSupportSubmodule_dense (g := g) (r := 0) (s := s) (σ := σ)).mono ?_
  intro v hv
  have h := (TensorHs.mem_finiteSupportSubmodule v).mp hv
  refine ⟨∑ i ∈ h.toFinset, v.coeff i • eigenvectorSmooth g 0 s i, ?_⟩
  apply TensorHs.ext
  funext i
  rw [ccTensorToHs_coeff, tensorL2Coeff_sum_eigenvectorSmooth]
  simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq]
  split <;> simp_all

end DifferentialGeometry.Analysis.Spectral

end
