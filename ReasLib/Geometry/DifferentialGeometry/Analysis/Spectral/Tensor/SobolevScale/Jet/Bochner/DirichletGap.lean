/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.Divergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.Basic
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem cc_mass_le
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ)
    (u : SmoothCcTensor g₀ 0 s) :
    (∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s,
      TensorEigenIdx.lambda (I := I) (M := M) m ^ (n + 1) *
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
          (SmoothCcTensor.toL2 u) m ^ 2) ≤
      ‖ccTensorToHs (I := I) (M := M) g₀ s (((n : ℕ) : ℝ) + 1) u‖ ^ 2 := by
  classical
  rw [ccToHs_norm_sq]
  have hrs := (ccTensorToHs (I := I) (M := M) g₀ s (((n : ℕ) : ℝ) + 1) u).weighted_summable
  refine Summable.tsum_le_tsum (fun m => ?_) ?_ hrs
  · have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) m :=
      tensor_lambda_nonneg (I := I) (M := M) m
    have hw : tensorSobolevWeight (I := I) (M := M) m (((n : ℕ) : ℝ) + 1) =
        (1 + TensorEigenIdx.lambda (I := I) (M := M) m) ^ (n + 1) := by
      unfold tensorSobolevWeight
      rw [show ((n : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hw]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hlam (by linarith) (n + 1)) (sq_nonneg _)
  · refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hrs
    · have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) m :=
        tensor_lambda_nonneg (I := I) (M := M) m
      positivity
    · have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) m :=
        tensor_lambda_nonneg (I := I) (M := M) m
      have hw : tensorSobolevWeight (I := I) (M := M) m (((n : ℕ) : ℝ) + 1) =
          (1 + TensorEigenIdx.lambda (I := I) (M := M) m) ^ (n + 1) := by
        unfold tensorSobolevWeight
        rw [show ((n : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hw]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlam (by linarith) (n + 1)) (sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma contract_eq_covGradBundleEquiv_symm_local
    (s : ℕ) (x : M) (v : TangentSpace I x) (A : TensorRSSpace 0 (s + 1) I x) :
    Tensor0SBundle.contractCovariant 0 s x v A =
      (Tensor0SBundle.covariantSlotBundleEquiv (I := I) (M := M) 0 s x).symm A v := by
  apply tensorRSSpace_ext 0 s x
  intro D
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  change Tensor0SSpace.eval _ m = Tensor0SSpace.eval _ m
  rw [Tensor0SBundle.covariantSlotBundleEquiv_symm_apply_eval (I := I) (M := M) 0 s x A v D m]
  rfl

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_eq_sum_contract_orthoFrame_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : TensorRSSpace 0 (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1) x A =
      ∑ a : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
        (Tensor0SBundle.contractCovariant 0 s x (e a) A) := by
  classical
  set Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x :=
    (Tensor0SBundle.covariantSlotBundleEquiv (I := I) (M := M) 0 s x).symm A with hΦ_def
  have hAeq : A = Tensor0SBundle.covariantSlotBundleEquiv (I := I) (M := M) 0 s x Φ := by
    rw [hΦ_def]
    exact ((Tensor0SBundle.covariantSlotBundleEquiv (I := I) (M := M) 0 s x).apply_symm_apply A).symm
  rw [hAeq]
  rw [riemannianFiberNormSq_covGradBundleEquiv_eq_sum_frame_rs (I := I) (M := M) g₀ 0 s x
    Φ e hn horth]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← hAeq, contract_eq_covGradBundleEquiv_symm_local (I := I) (M := M) s x (e a) A, hΦ_def]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_contract_le_succ_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : TensorRSSpace 0 (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (i : Fin n) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
        (Tensor0SBundle.contractCovariant 0 s x (e i) A) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1) x A := by
  classical
  rw [riemannianFiberNormSq_eq_sum_contract_orthoFrame_local (I := I) (M := M) g₀ s x A e hn horth]
  refine Finset.single_le_sum
    (f := fun a => riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
      (Tensor0SBundle.contractCovariant 0 s x (e a) A))
    (fun a _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 s x _) (Finset.mem_univ i)

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma covDivergenceRaw_eq_sum_contract_covDeriv_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)) (b : M) :
    covDivergenceRaw (I := I) (M := M) g₀ s V b =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.contractCovariant 0 s b (smoothOrthoFrame (I := I) g₀ b i b)
          (tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 1) V b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b))) := by
  classical
  rw [covDivergenceRaw_eq_codiffPsi_smoothOrthoFrame_trace (I := I) (M := M) g₀ s V b
    (fun i => smoothOrthoFrame (I := I) g₀ b i b)
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ b i j)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hSmooth_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z : M => TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
        (smoothOrthoFrame (I := I) g₀ b i z)) b :=
    (smoothOrthoFrame_smooth (I := I) g₀ b i).contMDiffAt.mdifferentiableAt (by simp)
  rw [codiffPsi_apply (I := I) (M := M) g₀ s V b hSmooth_at hSmooth_at]
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 0 (s + 1) V b
    (tangentSpaceModelContinuousLinearEquiv (I := I) b
      (smoothOrthoFrame (I := I) g₀ b i b)),
    ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_covGrad_eq_sum_frame_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)) (b : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1 + 1) b
        ((covGrad (I := I) (M := M) g₀ 0 (s + 1) V).toSection b) =
      ∑ i : Fin (Module.finrank ℝ E),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1) b
          (tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 1) V b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b))) := by
  classical
  rw [covGrad_toSection_apply (I := I) (M := M) g₀ 0 (s + 1) V b]
  rw [riemannianFiberNormSq_covGradBundleEquiv_eq_sum_frame_rs (I := I) (M := M) g₀ 0 (s + 1) b
    (tensorRSCovariantDerivative I M 0 (s + 1) (LeviCivita (I := I) g₀)
      (fun y : M => V.toSection y) b)
    (fun i => smoothOrthoFrame (I := I) g₀ b i b) rfl
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ b i j)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 0 (s + 1) V b
    (tangentSpaceModelContinuousLinearEquiv (I := I) b
      (smoothOrthoFrame (I := I) g₀ b i b)),
    ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_covDivergence_le_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)) (b : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s b (covDivergenceRaw (I := I) (M := M) g₀ s V b) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1 + 1) b
          ((covGrad (I := I) (M := M) g₀ 0 (s + 1) V).toSection b) := by
  classical
  set e : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g₀ b i b with he_def
  have horth : ∀ a c : Fin (Module.finrank ℝ E),
      g₀.inner b (e a) (e c) = if a = c then (1 : ℝ) else 0 :=
    fun a c => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ b a c
  set F : Fin (Module.finrank ℝ E) → TensorRSSpace 0 s I b :=
    fun i => Tensor0SBundle.contractCovariant 0 s b (e i)
      (tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 1) V b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b (e i))) with hF_def
  have hdiv_eq : covDivergenceRaw (I := I) (M := M) g₀ s V b = ∑ i, F i := by
    rw [covDivergenceRaw_eq_sum_contract_covDeriv_local (I := I) (M := M) g₀ s V b]
  rw [hdiv_eq]
  have hcard : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).card =
      Module.finrank ℝ E := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hsum_le := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g₀ 0 s b
    Finset.univ F
  rw [hcard] at hsum_le
  refine le_trans hsum_le ?_
  rw [riemannianFiberNormSq_covGrad_eq_sum_frame_local (I := I) (M := M) g₀ s V b]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ))
  rw [hF_def]
  exact riemannianFiberNormSq_contract_le_succ_local (I := I) (M := M) g₀ s b
    (tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 1) V b
      (tangentSpaceModelContinuousLinearEquiv (I := I) b (e i))) e rfl horth i

omit [CompactSpace M] in
lemma covDivergence_l2Norm_le_covGrad_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)) :
    ‖covDivergence (I := I) (M := M) g₀ s V‖ ≤
      Real.sqrt (Module.finrank ℝ E) *
        ‖covGrad (I := I) (M := M) g₀ 0 (s + 1) V‖ := by
  classical
  have hbound := tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g₀
    (c := s) 1 (fun _ => s + 1 + 1)
    (fun _ => covGrad (I := I) (M := M) g₀ 0 (s + 1) V)
    (covDivergence (I := I) (M := M) g₀ s V)
    (Real.sqrt (Module.finrank ℝ E)) (Real.sqrt_nonneg _) (fun x => ?_)
  · simpa only [Finset.sum_const, Finset.card_range, one_smul, one_nsmul] using hbound
  · rw [Finset.sum_range_one]
    rw [Real.sq_sqrt (by positivity)]
    rw [covDivergence_toSection_apply (I := I) (M := M) g₀ s V x]
    exact riemannianFiberNormSq_covDivergence_le_local (I := I) (M := M) g₀ s V x

private lemma add_cross_sq_le
    {a d cross c0 crc dim c1 sum : ℝ}
    (hcross : 2 * cross ≤ 2 * ((crc * sum) * (dim * (c1 * sum))))
    (hd : d ≤ c0 ^ 2 * sum ^ 2) :
    a + 2 * cross + d ≤ a + (c0 ^ 2 + 2 * (crc * (dim * c1))) * sum ^ 2 := by
  calc
    a + 2 * cross + d = a + (2 * cross + d) := by ring
    _ ≤ a + (2 * ((crc * sum) * (dim * (c1 * sum))) + c0 ^ 2 * sum ^ 2) :=
      add_le_add (le_refl a) (add_le_add hcross hd)
    _ = a + (c0 ^ 2 + 2 * (crc * (dim * c1))) * sum ^ 2 := by ring

private lemma sub_error_le_combined
    {base target err c k sum : ℝ}
    (hbase : base ≤ target + c * sum ^ 2)
    (herr : |err| ≤ k * sum ^ 2) :
    base - err ≤ target + (c + k) * sum ^ 2 := by
  calc
    base - err = base + -err := by ring
    _ ≤ (target + c * sum ^ 2) + |err| := add_le_add hbase (neg_le_abs err)
    _ ≤ (target + c * sum ^ 2) + k * sum ^ 2 :=
      add_le_add (le_refl (target + c * sum ^ 2)) herr
    _ = target + (c + k) * sum ^ 2 := by ring

private theorem rawConnLap_iteratedCovGrad_l2NormSq_le_iteratedCovGrad_rawConnLap_base_add_lower
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖rawTensorConnLapSmooth (I := I) g₀ 0 (s + k)
          (iteratedCovGrad (I := I) g₀ 0 s k u)‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 s k
            (rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2
        + C * (∑ a ∈ Finset.range (k + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  classical
  rcases k with _ | j
  · refine ⟨0, le_refl _, fun u => ?_⟩
    have hD0 :
        rawTensorConnLapSmooth (I := I) g₀ 0 (s + 0)
            (iteratedCovGrad (I := I) g₀ 0 s 0 u) =
          iteratedCovGrad (I := I) g₀ 0 s 0
            (rawTensorConnLapSmooth (I := I) g₀ 0 s u) := by
      simp only [iteratedCovGrad_zero, Nat.add_zero]
    rw [hD0]
    simp
  · obtain ⟨Cfun, hCfun_nn, hCfun⟩ :=
      iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g₀ (j + 1) s
    obtain ⟨Crc, hCrc_nn, hCrc⟩ :=
      exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g₀ j s
    set dimR : ℝ := Real.sqrt (Module.finrank ℝ E) with hdimR
    have hdimR_nn : 0 ≤ dimR := Real.sqrt_nonneg _
    refine ⟨(Cfun 0) ^ 2 + 2 * (Crc * (dimR * Cfun 1)),
      add_nonneg (sq_nonneg _)
        (by have := hCfun_nn 0; have := hCfun_nn 1
            exact mul_nonneg (by norm_num)
              (mul_nonneg hCrc_nn (mul_nonneg hdimR_nn (hCfun_nn 1)))),
      fun u => ?_⟩
    set SUM : ℝ := ∑ a ∈ Finset.range (j + 1 + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ with hSUM
    have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
    set B : SmoothCcTensor g₀ 0 (s + (j + 1)) :=
      rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
        (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u) with hB_def
    set A : SmoothCcTensor g₀ 0 (s + (j + 1)) :=
      iteratedCovGrad (I := I) g₀ 0 s (j + 1)
        (rawTensorConnLapSmooth (I := I) g₀ 0 s u) with hA_def
    set D : SmoothCcTensor g₀ 0 (s + (j + 1)) := B - A with hD_def
    have hBAD : B = A + D := by rw [hD_def]; abel
    have hnorm_add :
        ‖B‖ ^ 2 = ‖A‖ ^ 2 + 2 * (⟪A, D⟫_ℝ : ℝ) + ‖D‖ ^ 2 := by
      rw [hBAD, ← SmoothCcTensor.norm_toL2 (A + D), map_add,
        @norm_add_sq_real _ _ _ (SmoothCcTensor.toL2 A) (SmoothCcTensor.toL2 D),
        SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2,
        SmoothCcTensor.inner_toL2]
    have hD_eq_comm : D =
        rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
            (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u) -
          iteratedCovGrad (I := I) g₀ 0 s (j + 1)
            (rawTensorConnLapSmooth (I := I) g₀ 0 s u) := by
      rw [hD_def, hB_def, hA_def]
    have hDnorm : ‖D‖ ≤ Cfun 0 * SUM := by
      have h := hCfun 0 u
      simp only [iteratedCovGrad_zero, Nat.add_zero] at h
      rw [hD_eq_comm]
      refine le_trans h ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCfun_nn 0)
      rw [hSUM]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
      intro b hb; rw [Finset.mem_range] at hb ⊢; omega
    have hgradDnorm :
        ‖covGrad (I := I) (M := M) g₀ 0 (s + (j + 1)) D‖ ≤ Cfun 1 * SUM := by
      have h := hCfun 1 u
      have hcovD :
          ‖covGrad (I := I) (M := M) g₀ 0 (s + (j + 1)) D‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 (s + (j + 1)) 1
              (rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
                  (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u) -
                iteratedCovGrad (I := I) g₀ 0 s (j + 1)
                  (rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ := by
        rw [hD_eq_comm]
        simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
      rw [hcovD]
      have hrange : ∑ a ∈ Finset.range (j + 1 + 1 + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ = SUM := by
        rw [hSUM, show j + 1 + 1 + 1 = j + 1 + 2 from by omega]
      rw [hrange] at h
      exact h
    set T : SmoothCcTensor g₀ 0 (s + j) :=
      iteratedCovGrad (I := I) g₀ 0 s j (rawTensorConnLapSmooth (I := I) g₀ 0 s u) with hT_def
    have hA_covGrad : A = covGrad (I := I) (M := M) g₀ 0 (s + j) T := by
      rw [hA_def, hT_def, iteratedCovGrad_succ]
    have hTnorm : ‖T‖ ≤ Crc * SUM := by
      have h := hCrc u
      rw [hT_def]
      refine le_trans h ?_
      refine mul_le_mul_of_nonneg_left ?_ hCrc_nn
      rw [hSUM, show j + 3 = j + 1 + 2 from by omega]
    have hcovDivD :
        ‖covDivergence (I := I) (M := M) g₀ (s + j) D‖ ≤ dimR * (Cfun 1 * SUM) := by
      have hp1 := covDivergence_l2Norm_le_covGrad_local (I := I) (M := M) g₀ (s + j) D
      refine le_trans hp1 ?_
      exact mul_le_mul_of_nonneg_left hgradDnorm hdimR_nn
    have hIBP :
        (⟪A, D⟫_ℝ : ℝ) =
          - tensorL2Inner (I := I) (M := M) g₀ 0 (s + j) T.toFun
              (covDivergence (I := I) (M := M) g₀ (s + j) D).toFun := by
      rw [SmoothCcTensor.inner_def A D, hA_covGrad]
      exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
        (I := I) (M := M) g₀ (s + j) T D
    have hcross_abs : |(⟪A, D⟫_ℝ : ℝ)| ≤ (Crc * SUM) * (dimR * (Cfun 1 * SUM)) := by
      rw [hIBP, abs_neg]
      have habs_inner :
          |tensorL2Inner (I := I) (M := M) g₀ 0 (s + j) T.toFun
              (covDivergence (I := I) (M := M) g₀ (s + j) D).toFun| ≤
            ‖T‖ * ‖covDivergence (I := I) (M := M) g₀ (s + j) D‖ := by
        rw [show tensorL2Inner (I := I) (M := M) g₀ 0 (s + j) T.toFun
              (covDivergence (I := I) (M := M) g₀ (s + j) D).toFun =
            (⟪T, covDivergence (I := I) (M := M) g₀ (s + j) D⟫_ℝ : ℝ) from
          (SmoothCcTensor.inner_def T (covDivergence (I := I) (M := M) g₀ (s + j) D)).symm]
        exact abs_real_inner_le_norm T (covDivergence (I := I) (M := M) g₀ (s + j) D)
      refine le_trans habs_inner ?_
      exact mul_le_mul hTnorm hcovDivD (norm_nonneg _)
        (mul_nonneg hCrc_nn hSUM_nn)
    have hDnorm_sq : ‖D‖ ^ 2 ≤ (Cfun 0) ^ 2 * SUM ^ 2 := by
      have h1 : ‖D‖ ^ 2 ≤ (Cfun 0 * SUM) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hDnorm 2
      calc ‖D‖ ^ 2 ≤ (Cfun 0 * SUM) ^ 2 := h1
        _ = (Cfun 0) ^ 2 * SUM ^ 2 := by ring
    rw [show ‖rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
          (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u)‖ ^ 2 = ‖B‖ ^ 2 from rfl,
      show ‖iteratedCovGrad (I := I) g₀ 0 s (j + 1)
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2 = ‖A‖ ^ 2 from rfl,
      hnorm_add]
    have hcross_le : 2 * (⟪A, D⟫_ℝ : ℝ) ≤
        2 * ((Crc * SUM) * (dimR * (Cfun 1 * SUM))) := by
      have := (abs_le.mp hcross_abs).2
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    exact add_cross_sq_le hcross_le hDnorm_sq

private theorem iteratedCovGrad_l2NormSq_succ_le_rawConnLap_base_add_lower
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 ≤
        ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
            (rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2
        + C * (∑ a ∈ Finset.range (k + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  classical
  obtain ⟨Cgap, hCgap_nn, hgap⟩ :=
    rawConnLap_iteratedCovGrad_l2NormSq_le_iteratedCovGrad_rawConnLap_base_add_lower
      (I := I) (M := M) g₀ s k
  obtain ⟨K, hK_nn, hK⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g₀ (s + k)
  refine ⟨Cgap + K 0, add_nonneg hCgap_nn (hK_nn 0), fun u => ?_⟩
  set P : SmoothCcTensor g₀ 0 (s + k) := iteratedCovGrad (I := I) g₀ 0 s k u with hP_def
  set SUM : ℝ := ∑ a ∈ Finset.range (k + 2), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ with hSUM
  have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hPnorm : ‖P‖ ≤ SUM := by
    rw [hP_def, hSUM]
    refine Finset.single_le_sum (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a u‖)
      (fun a _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hgradP_eq : covGrad (I := I) (M := M) g₀ 0 (s + k) P =
      iteratedCovGrad (I := I) g₀ 0 s (k + 1) u := by
    rw [hP_def, iteratedCovGrad_succ]
  have hgradPnorm : ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ ≤ SUM := by
    rw [hgradP_eq, hSUM]
    refine Finset.single_le_sum (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a u‖)
      (fun a _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hLHS_eq : iteratedCovGrad (I := I) g₀ 0 s (k + 2) u =
      covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
        (covGrad (I := I) (M := M) g₀ 0 (s + k) P) := by
    rw [hP_def]
    rfl
  have hLHS_norm_sq :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 =
        tensorL2Norm (I := I) (M := M) g₀ 0 (s + k + 1 + 1)
            (covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
              (covGrad (I := I) (M := M) g₀ 0 (s + k) P)).toFun ^ 2 := by
    rw [SmoothCcTensor.norm_toL2, hLHS_eq,
      DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g₀
        (covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P))]
  have hweitz := weitzenbock_integrated_covGrad_l2_normSq (I := I) (M := M) g₀ (s + k) P
  have hcurv_eq :
      rawTensorConnLapSmooth (I := I) g₀ 0 (s + k + 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P) -
        covGrad (I := I) (M := M) g₀ 0 (s + k)
          (rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P) =
      pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P := rfl
  rw [hcurv_eq] at hweitz
  have hbase_eq :
      tensorL2Norm (I := I) (M := M) g₀ 0 (s + k)
          (rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P).toFun ^ 2 =
        ‖rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P‖ ^ 2 := by
    rw [DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
      (I := I) (M := M) g₀ (rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P)]
  have hpair_le :
      |tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun| ≤
        ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ *
          ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := by
    have habs :
        tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
            (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun =
          (⟪pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P,
              covGrad (I := I) (M := M) g₀ 0 (s + k) P⟫_ℝ : ℝ) :=
      (SmoothCcTensor.inner_def (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P)
        (covGrad (I := I) (M := M) g₀ 0 (s + k) P)).symm
    rw [habs]
    exact abs_real_inner_le_norm
      (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P)
      (covGrad (I := I) (M := M) g₀ 0 (s + k) P)
  have hcurvnorm :
      ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ ≤ K 0 * SUM := by
    have hKb := hK 0 P
    have hsumexp :
        ∑ a ∈ Finset.range (0 + 2), ‖iteratedCovGrad (I := I) g₀ 0 (s + k) a P‖ =
          ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := by
      rw [show (0 + 2) = 2 by ring, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero]
    rw [iteratedCovGrad_zero] at hKb
    rw [hsumexp] at hKb
    refine le_trans hKb ?_
    have hsum_le : ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ ≤ SUM := by
      have hPexpand : ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s k u‖ +
            ‖iteratedCovGrad (I := I) g₀ 0 s (k + 1) u‖ := by
        rw [hgradP_eq, hP_def]
      rw [hPexpand, hSUM]
      have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_range]; omega
      have hsub :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun a _ _ => norm_nonneg (iteratedCovGrad (I := I) g₀ 0 s a u))
      have hpairsum :
          ∑ a ∈ ({k, k + 1} : Finset ℕ), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 s k u‖ +
              ‖iteratedCovGrad (I := I) g₀ 0 s (k + 1) u‖ := by
        rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      rw [hpairsum] at hsub
      exact hsub
    exact mul_le_mul_of_nonneg_left hsum_le (hK_nn 0)
  have hpair_bound :
      |tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun| ≤ K 0 * SUM ^ 2 := by
    calc |tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
            (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun|
        ≤ ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ *
            ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := hpair_le
      _ ≤ (K 0 * SUM) * SUM := by
          refine mul_le_mul hcurvnorm hgradPnorm (norm_nonneg _) ?_
          exact mul_nonneg (hK_nn 0) hSUM_nn
      _ = K 0 * SUM ^ 2 := by ring
  have hbase_le := hgap u
  rw [← hP_def] at hbase_le
  have hbase_toL2 :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ 0 s k
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_toL2]
  rw [hLHS_norm_sq, hweitz, hbase_eq, hbase_toL2]
  exact sub_error_le_combined hbase_le hpair_bound

private theorem spectralModeMass_base0
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (u : SmoothCcTensor g₀ 0 s) :
    ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (0 + 1) u)‖ ^ 2 =
      ∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (0 + 1) *
          (tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
              (SmoothCcTensor.toL2 u) m) ^ 2 := by
  have hcov : iteratedCovGrad (I := I) g₀ 0 s (0 + 1) u =
      covGrad (I := I) (M := M) g₀ 0 s (rawTensorConnLapIter (I := I) g₀ 0 s 0 u) := by
    rw [rawTensorConnLapIter_zero]
    rfl
  rw [show ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (0 + 1) u)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ 0 s (0 + 1) u‖ ^ 2 by
      rw [SmoothCcTensor.norm_toL2], hcov]
  rw [covIter_tsum (I := I) (M := M) g₀ s 0 u]

private theorem spectralModeMass_base1
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (1 + 1) u)‖ ^ 2 ≤
        (∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (1 + 1) *
            (tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 u) m) ^ 2)
        + C * ‖ccTensorToHs (I := I) (M := M) g₀ s ((1 : ℕ) : ℝ) u‖ ^ 2 := by
  classical
  obtain ⟨Cstep, hCstep_nn, hCstep⟩ :=
    iteratedCovGrad_l2NormSq_succ_le_rawConnLap_base_add_lower (I := I) (M := M) g₀ s 0
  obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
    hsJet_le (I := I) (M := M) g₀ s 1
  refine ⟨Cstep * Csob ^ 2, by positivity, fun u => ?_⟩
  have hS := hCstep u
  have hbase0 :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s 0
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2 =
        ∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (1 + 1) *
            (tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 u) m) ^ 2 := by
    rw [iteratedCovGrad_zero,
      show rawTensorConnLapSmooth (I := I) g₀ 0 s u =
        rawTensorConnLapIter (I := I) g₀ 0 s 1 u by rw [rawTensorConnLapIter_succ,
          rawTensorConnLapIter_zero],
      rawIter_tsum (I := I) (M := M) g₀ s 1 u]
  have hSobu := hCsob u
  set SUM := ∑ a ∈ Finset.range (0 + 2), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ with hSUM
  have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  set HN := ‖ccTensorToHs (I := I) (M := M) g₀ s ((1 : ℕ) : ℝ) u‖ with hHN
  have hHN_nn : (0 : ℝ) ≤ HN := norm_nonneg _
  have hSobidx : SUM ≤ Csob * HN := by
    have hh : ∑ a ∈ Finset.range (1 + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ ≤
        Csob * ‖ccTensorToHs (I := I) (M := M) g₀ s ((1 : ℕ) : ℝ) u‖ := hSobu
    rw [hSUM, hHN, show (0 + 2) = (1 + 1) by ring]
    exact hh
  have hstep_sq : Cstep * SUM ^ 2 ≤ (Cstep * Csob ^ 2) * HN ^ 2 := by
    have h1 : SUM ^ 2 ≤ (Csob * HN) ^ 2 := pow_le_pow_left₀ hSUM_nn hSobidx 2
    calc Cstep * SUM ^ 2 ≤ Cstep * (Csob * HN) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hCstep_nn
      _ = (Cstep * Csob ^ 2) * HN ^ 2 := by ring
  calc ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (1 + 1) u)‖ ^ 2
      ≤ ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s 0
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2 + Cstep * SUM ^ 2 := hS
    _ = (∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (1 + 1) *
            (tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 u) m) ^ 2) + Cstep * SUM ^ 2 := by rw [hbase0]
    _ ≤ (∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (1 + 1) *
            (tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 u) m) ^ 2) + (Cstep * Csob ^ 2) * HN ^ 2 := by
        linarith [hstep_sq]

private theorem exists_iteratedCovGrad_l2NormSq_le_spectralModeMass_succ_add_lower
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : SmoothCcTensor g₀ 0 s),
        ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (n + 1) u)‖ ^ 2 ≤
          (∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
              (I := I) (M := M) g₀ 0 s,
            (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (n + 1) *
              (tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                  (SmoothCcTensor.toL2 u) m) ^ 2) +
            C * ‖ccTensorToHs (I := I) (M := M) g₀ s ((n : ℕ) : ℝ) u‖ ^ 2 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n, IH with
    | 0, _ =>
      refine ⟨0, le_refl _, fun u => ?_⟩
      rw [spectralModeMass_base0 (I := I) (M := M) g₀ s u]
      simp
    | 1, _ => exact spectralModeMass_base1 (I := I) (M := M) g₀ s
    | (Nat.succ (Nat.succ N)), IH =>
      obtain ⟨Cstep, hCstep_nn, hCstep⟩ :=
        iteratedCovGrad_l2NormSq_succ_le_rawConnLap_base_add_lower (I := I) (M := M) g₀ s (N + 1)
      obtain ⟨Cih, hCih_nn, hCih⟩ := IH N (by omega)
      obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
        hsJet_le (I := I) (M := M) g₀ s (N + 2)
      refine ⟨Cstep * Csob ^ 2 + Cih, by positivity, fun u => ?_⟩
      have hS := hCstep u
      have hIH := hCih (rawTensorConnLapSmooth (I := I) g₀ 0 s u)
      have hHsh := ccTensorToHs_rawTensorConnLapSmooth_le g₀ ((N : ℕ) : ℝ) u
      have hSobu := hCsob u
      have hLHSidx : (N + 1 + 2) = (N + 2 + 1) := by ring
      rw [hLHSidx] at hS
      have hTopShift :
          (∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
              (I := I) (M := M) g₀ 0 s,
            (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (N + 1) *
              (tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                  (SmoothCcTensor.toL2 (rawTensorConnLapSmooth (I := I) g₀ 0 s u)) m) ^ 2) =
            ∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
                (I := I) (M := M) g₀ 0 s,
              (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (N + 2 + 1) *
                (tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                    (SmoothCcTensor.toL2 u) m) ^ 2 := by
        refine tsum_congr (fun m => ?_)
        rw [rawLap_coeff (I := I) (M := M) g₀ s
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s) u m]
        set L := TensorEigenIdx.lambda (I := I) (M := M) m with hL
        set c := tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
          (SmoothCcTensor.toL2 u) m with hc
        rw [show (- L * c) ^ 2 = L ^ 2 * c ^ 2 by ring,
          show N + 2 + 1 = (N + 1) + 2 by ring, pow_add]
        ring
      rw [hTopShift] at hIH
      have hHidx : ((N : ℕ) : ℝ) + 2 = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hHidx] at hHsh
      set A := ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (N + 1)
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2 with hA
      set TOPg := ∑' m : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (TensorEigenIdx.lambda (I := I) (M := M) m) ^ (N + 2 + 1) *
            (tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 u) m) ^ 2 with hTOPg
      set SUM := (∑ a ∈ Finset.range ((N + 1) + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) with hSUM
      set HN := ‖ccTensorToHs (I := I) (M := M) g₀ s ((N : ℕ) : ℝ)
          (rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ with hHN
      set HNu := ‖ccTensorToHs (I := I) (M := M) g₀ s ((N + 2 : ℕ) : ℝ) u‖ with hHNu
      have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
      have hHN_nn : (0 : ℝ) ≤ HN := norm_nonneg _
      have hHNu_nn : (0 : ℝ) ≤ HNu := norm_nonneg _
      have hSob_le : SUM ≤ Csob * HNu := by
        have hSobu' : ∑ a ∈ Finset.range ((N + 2) + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ ≤
              Csob * ‖ccTensorToHs (I := I) (M := M) g₀ s ((N + 2 : ℕ) : ℝ) u‖ := hSobu
        rw [hSUM, hHNu, show ((N + 1) + 2) = ((N + 2) + 1) by ring]
        exact hSobu'
      have hIH_H : Cih * HN ^ 2 ≤ Cih * HNu ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hCih_nn
        exact pow_le_pow_left₀ hHN_nn hHsh 2
      have hStep_sq : Cstep * SUM ^ 2 ≤ (Cstep * Csob ^ 2) * HNu ^ 2 := by
        have h1 : SUM ^ 2 ≤ (Csob * HNu) ^ 2 := pow_le_pow_left₀ hSUM_nn hSob_le 2
        calc Cstep * SUM ^ 2 ≤ Cstep * (Csob * HNu) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 hCstep_nn
          _ = (Cstep * Csob ^ 2) * HNu ^ 2 := by ring
      have hgoal : ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (N + 2 + 1) u)‖ ^ 2 ≤
          TOPg + (Cstep * Csob ^ 2 + Cih) * HNu ^ 2 := by
        calc ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (N + 2 + 1) u)‖ ^ 2
            ≤ A + Cstep * SUM ^ 2 := hS
          _ ≤ (TOPg + Cih * HN ^ 2) + Cstep * SUM ^ 2 := by linarith [hIH]
          _ ≤ TOPg + (Cstep * Csob ^ 2 + Cih) * HNu ^ 2 := by nlinarith [hIH_H, hStep_sq]
      exact hgoal

theorem cc_dirichlet_gap
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ Cgap : ℝ, 0 ≤ Cgap ∧
      ∀ (u : SmoothCcTensor g₀ 0 s),
        ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (n + 1) u)‖ ^ 2 ≤
          ‖ccTensorToHs (I := I) (M := M) g₀ s (((n : ℕ) : ℝ) + 1) u‖ ^ 2 +
            Cgap * ‖ccTensorToHs (I := I) (M := M) g₀ s ((n : ℕ) : ℝ) u‖ ^ 2 := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_iteratedCovGrad_l2NormSq_le_spectralModeMass_succ_add_lower (I := I) (M := M) g₀ s n
  refine ⟨C, hC_nn, fun u => ?_⟩
  exact (hC u).trans (add_le_add_left (cc_mass_le g₀ s n u) _)

/-- Nonsquared form of the Dirichlet estimate, with leading coefficient one. -/
theorem exists_iteratedCovGrad_succ_le_tensorHs_add_mul_tensorHs
    (g : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 s,
      ‖iteratedCovGrad g 0 s (n + 1) S‖ ≤
        ‖ccTensorToHs g s ((n : ℝ) + 1) S‖ + C * ‖ccTensorToHs g s (n : ℝ) S‖ := by
  obtain ⟨C, hC, h⟩ := cc_dirichlet_gap g s n
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun S => ?_⟩
  have hS := h S
  rw [SmoothCcTensor.norm_toL2] at hS
  apply le_of_sq_le_sq _ (by positivity)
  refine hS.trans ?_
  rw [add_sq, mul_pow, Real.sq_sqrt hC]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

/-- Control the top covariant derivative with leading coefficient one on
the Laplacian and a lower-order error. -/
theorem iteratedCovGrad_le_connLap_add (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 s,
      ‖iteratedCovGrad g 0 s (k + 2) S‖ ≤
        ‖ccTensorToHs g s (k : ℝ) (rawTensorConnLapSmooth g 0 s S)‖ +
          C * ‖ccTensorToHs g s ((k + 1 : ℕ) : ℝ) S‖ := by
  obtain ⟨C, hC, h⟩ := exists_iteratedCovGrad_succ_le_tensorHs_add_mul_tensorHs g s (k + 1)
  refine ⟨1 + C, by positivity, fun S => ?_⟩
  have hS := h S
  rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hS
  refine hS.trans ?_
  rw [add_mul, one_mul, ← add_assoc]
  exact add_le_add_left ((ccTensorToHs_add_two_le g k S).trans
    (add_le_add_right (ccTensorToHs_norm_monotone g S (Nat.le_succ k)) _)) _


/-- The top derivative carries the sharp coefficient. A product of two consecutive
jet sums costs an arbitrarily small additional fraction of the top energy. -/
theorem cc_dirichlet_jet_energy_le (g : SmoothRiemannianMetric I M) (s n : ℕ)
    {κ C ε : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ S : SmoothCcTensor g 0 s,
      κ * ‖SmoothCcTensor.toL2 (iteratedCovGrad g 0 s (n + 1) S)‖ ^ 2 +
        C * ((∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g 0 s j S‖) *
          (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad g 0 s j S‖)) ≤
        (κ + ε) * ‖ccTensorToHs g s ((n : ℝ) + 1) S‖ ^ 2 +
          D * ‖ccTensorToHs g s (n : ℝ) S‖ ^ 2 := by
  obtain ⟨G, hG, hgap⟩ := cc_dirichlet_gap g s n
  obtain ⟨K, hK, hjet⟩ := hsJet_le g s n
  refine ⟨(κ + ε) * G + (C + C ^ 2 / (4 * ε)) * K ^ 2, by positivity, fun S => ?_⟩
  let J := ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g 0 s j S‖
  let X := ‖iteratedCovGrad g 0 s (n + 1) S‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hX := hgap S
  rw [SmoothCcTensor.norm_toL2] at hX
  have h₁ := mul_le_mul_of_nonneg_left hX (show 0 ≤ κ + ε by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ (hjet S) 2)
    (show 0 ≤ C + C ^ 2 / (4 * ε) by positivity)
  have hy : C * (J * X) ≤ ε * X ^ 2 + C ^ 2 / (4 * ε) * J ^ 2 := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2 * ε * X - C * J)]
  rw [SmoothCcTensor.norm_toL2, Finset.sum_range_succ _ (n + 1)]
  dsimp only [J, X] at *
  nlinarith only [h₁, h₂, hy]

end Spectral
end Analysis
end DifferentialGeometry

end
