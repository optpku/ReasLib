/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ParametricSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CoefficientIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PointwiseInner.Algebra
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod

open DifferentialGeometry.TensorMetric (abs_tensorInnerPointwise_le_mul riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg tensorInnerPointwise
  tensorInnerPointwise_add_left tensorInnerPointwise_add_right tensorInnerPointwise_nonneg
  tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right tensorInnerPointwise_symm
  tensorPointwiseNorm)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (pathIntegralCoeffField
  pathIntegralCoeffField_toSection pathIntegralFib pathIntegralFib_toModel
  joint_riemannianFiberNormSq_cont)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorPointwiseNorm_add_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T : TensorRSModel r s ℝ E) :
    tensorPointwiseNorm (I := I) (M := M) g r s x (S + T) ≤
      tensorPointwiseNorm (I := I) (M := M) g r s x S +
        tensorPointwiseNorm (I := I) (M := M) g r s x T := by
  unfold tensorPointwiseNorm
  set qSS := tensorInnerPointwise (I := I) (M := M) g r s x S S with hqSS
  set qTT := tensorInnerPointwise (I := I) (M := M) g r s x T T with hqTT
  set qST := tensorInnerPointwise (I := I) (M := M) g r s x S T with hqST
  have hSS_nn : 0 ≤ qSS := tensorInnerPointwise_nonneg (I := I) (M := M) g r s x S
  have hTT_nn : 0 ≤ qTT := tensorInnerPointwise_nonneg (I := I) (M := M) g r s x T
  have hexpand : tensorInnerPointwise (I := I) (M := M) g r s x (S + T) (S + T) =
      qSS + qST + (qST + qTT) := by
    rw [tensorInnerPointwise_add_left, tensorInnerPointwise_add_right,
      tensorInnerPointwise_add_right]
    have hcomm : tensorInnerPointwise (I := I) (M := M) g r s x T S = qST := by
      rw [hqST, tensorInnerPointwise_symm]
    rw [hcomm]
  have hcs : |qST| ≤ Real.sqrt qSS * Real.sqrt qTT := by
    have := abs_tensorInnerPointwise_le_mul (I := I) (M := M) g r s x S T
    simpa only [tensorPointwiseNorm] using this
  have hqST_le : qST ≤ Real.sqrt qSS * Real.sqrt qTT :=
    le_trans (le_abs_self qST) hcs
  have hsumeq : Real.sqrt qSS + Real.sqrt qTT =
      Real.sqrt ((Real.sqrt qSS + Real.sqrt qTT) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm
  rw [hexpand, hsumeq]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt qSS + Real.sqrt qTT) ^ 2 =
      qSS + 2 * (Real.sqrt qSS * Real.sqrt qTT) + qTT := by
    rw [add_pow_two, Real.sq_sqrt hSS_nn, Real.sq_sqrt hTT_nn]; ring
  rw [hsq]
  nlinarith only [hqST_le]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorPointwiseNorm_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (a : ℝ) (S : TensorRSModel r s ℝ E) :
    tensorPointwiseNorm (I := I) (M := M) g r s x (a • S) =
      |a| * tensorPointwiseNorm (I := I) (M := M) g r s x S := by
  have : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    Tensor0SBundle.tensorRSModelNormedSpace r s
  unfold tensorPointwiseNorm
  rw [tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]
  rw [show a * (a * tensorInnerPointwise (I := I) (M := M) g r s x S S) =
      a ^ 2 * tensorInnerPointwise (I := I) (M := M) g r s x S S from by ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorPointwiseNorm_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S : TensorRSModel r s ℝ E) :
    0 ≤ tensorPointwiseNorm (I := I) (M := M) g r s x S :=
  Real.sqrt_nonneg _

def tensorPointwiseSeminorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    Seminorm ℝ (TensorRSModel r s ℝ E) :=
  Seminorm.of (tensorPointwiseNorm (I := I) (M := M) g r s x)
    (tensorPointwiseNorm_add_le (I := I) (M := M) g r s x)
    (fun a S => by
      rw [tensorPointwiseNorm_smul (I := I) (M := M) g r s x a S, Real.norm_eq_abs])

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem tensorPointwiseSeminorm_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S : TensorRSModel r s ℝ E) :
    tensorPointwiseSeminorm (I := I) (M := M) g r s x S =
      tensorPointwiseNorm (I := I) (M := M) g r s x S := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorPointwiseNorm_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    Continuous (tensorPointwiseNorm (I := I) (M := M) g r s x) := by
  have : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    Tensor0SBundle.tensorRSModelNormedSpace r s
  have : FiniteDimensional ℝ (TensorRSModel r s ℝ E) :=
    Tensor0SBundle.tensorRSModel_finiteDimensional r s
  set b : TensorRSModel r s ℝ E → TensorRSModel r s ℝ E → ℝ :=
    fun S T => tensorInnerPointwise (I := I) (M := M) g r s x S T with hb
  have : IsModuleTopology ℝ (TensorRSModel r s ℝ E) := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℝ ℝ := isModuleTopologyOfFiniteDimensional
  let bl : TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ b
      (fun S₁ S₂ T => tensorInnerPointwise_add_left (I := I) (M := M) g r s x S₁ S₂ T)
      (fun c S T => by
        simp only [hb, smul_eq_mul]
        exact tensorInnerPointwise_smul_left (I := I) (M := M) g r s x c S T)
      (fun S T₁ T₂ => tensorInnerPointwise_add_right (I := I) (M := M) g r s x S T₁ T₂)
      (fun c S T => by
        simp only [hb, smul_eq_mul]
        exact tensorInnerPointwise_smul_right (I := I) (M := M) g r s x c S T)
  have hbil : Continuous
      (fun p : TensorRSModel r s ℝ E × TensorRSModel r s ℝ E => bl p.1 p.2) :=
    IsModuleTopology.continuous_bilinear_of_finite_left bl
  have hdiag : Continuous (fun S : TensorRSModel r s ℝ E => b S S) := by
    have hcomp : Continuous (fun S : TensorRSModel r s ℝ E => bl S S) :=
      hbil.comp (continuous_id.prodMk continuous_id)
    exact hcomp
  unfold tensorPointwiseNorm
  exact Real.continuous_sqrt.comp hdiag

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorPointwiseNorm_intervalIntegral_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (f : ℝ → TensorRSModel r s ℝ E)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    tensorPointwiseNorm (I := I) (M := M) g r s x (∫ t in (0 : ℝ)..1, f t) ≤
      ∫ t in (0 : ℝ)..1, tensorPointwiseNorm (I := I) (M := M) g r s x (f t) := by
  classical
  set p : Seminorm ℝ (TensorRSModel r s ℝ E) :=
    tensorPointwiseSeminorm (I := I) (M := M) g r s x with hp_def
  have hp_cont : Continuous (p : TensorRSModel r s ℝ E → ℝ) := by
    have hpeq : (p : TensorRSModel r s ℝ E → ℝ) =
        tensorPointwiseNorm (I := I) (M := M) g r s x := rfl
    rw [hpeq]; exact tensorPointwiseNorm_continuous (I := I) (M := M) g r s x
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    norm_num
  have hf_meas : ContinuousOn f (Set.Ioc (0 : ℝ) 1) := hf.mono Set.Ioc_subset_Icc_self
  have hf_int : Integrable f (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpf_int : Integrable (fun t => p (f t)) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    ((hp_cont.comp_continuousOn hf).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hjensen :
      p (∫ t, f t ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ≤
        ∫ t, p (f t) ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    p.convexOn.map_integral_le hp_cont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hf_int hpf_int
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact hjensen

private theorem sq_intervalIntegral_le_intervalIntegral_sq
    (h : ℝ → ℝ) (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, h t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (h t) ^ 2 := by
  classical
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    norm_num
  have hcontIoc : ContinuousOn h (Set.Ioc (0 : ℝ) 1) := hcont.mono Set.Ioc_subset_Icc_self
  have hint : Integrable h (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hintsq : Integrable (fun t => (h t) ^ 2) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (((continuous_pow 2).comp_continuousOn hcont).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hconvex : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ 2) :=
    Even.convexOn_pow (by decide)
  have hjensen :
      (∫ t, h t ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ^ 2 ≤
        ∫ t, (h t) ^ 2 ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    have := hconvex.map_integral_le (f := h) (by fun_prop) isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hint hintsq
    simpa using this
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact hjensen

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_pathIntegralCoeffField_le_intervalIntegral
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ)
    (x : M) :
    IntervalIntegrable (fun t => riemannianFiberNormSq g₀ r s x ((Φ t).toSection x)) volume 0 1 ∧
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x
        ((pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x) ≤
      ∫ t in (0 : ℝ)..1,
        riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((Φ t).toSection x) := by
  classical
  have hcont := (jointContMDiff_toModel_continuous_slice g₀ r s Φ S hjoint x).mono
    (show Set.Icc (0 : ℝ) 1 ⊆ S by rwa [← Set.uIcc_of_le zero_le_one])
  set f : ℝ → TensorRSModel r s ℝ E :=
    fun t => TensorRSSpace.toModel ((Φ t).toSection x) with hf_def
  have hfns : riemannianFiberNormSq (I := I) (M := M) g₀ r s x
      ((pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x) =
      tensorPointwiseNorm (I := I) (M := M) g₀ r s x (∫ t in (0 : ℝ)..1, f t) ^ 2 := by
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
    rw [pathIntegralCoeffField_toSection, pathIntegralFib_toModel]
    unfold tensorPointwiseNorm
    rw [Real.sq_sqrt (tensorInnerPointwise_nonneg (I := I) (M := M) g₀ r s x _)]
  have hpt : ∀ t : ℝ,
      tensorPointwiseNorm (I := I) (M := M) g₀ r s x (f t) ^ 2 =
        riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((Φ t).toSection x) := by
    intro t
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
    unfold tensorPointwiseNorm
    rw [Real.sq_sqrt (tensorInnerPointwise_nonneg (I := I) (M := M) g₀ r s x _)]
  have hnormcont : ContinuousOn (fun t : ℝ =>
      tensorPointwiseNorm (I := I) (M := M) g₀ r s x (f t)) (Set.Icc (0 : ℝ) 1) :=
    (tensorPointwiseNorm_continuous (I := I) (M := M) g₀ r s x).comp_continuousOn hcont
  constructor
  · have hc : ContinuousOn
        (fun t => riemannianFiberNormSq g₀ r s x ((Φ t).toSection x)) (Set.Icc (0 : ℝ) 1) :=
      (hnormcont.pow 2).congr (fun t _ => (hpt t).symm)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  rw [hfns]
  have hjensen : tensorPointwiseNorm (I := I) (M := M) g₀ r s x (∫ t in (0 : ℝ)..1, f t) ≤
      ∫ t in (0 : ℝ)..1, tensorPointwiseNorm (I := I) (M := M) g₀ r s x (f t) :=
    tensorPointwiseNorm_intervalIntegral_le (I := I) (M := M) g₀ r s x f hcont
  have hnn : 0 ≤ tensorPointwiseNorm (I := I) (M := M) g₀ r s x (∫ t in (0 : ℝ)..1, f t) :=
    tensorPointwiseNorm_nonneg (I := I) (M := M) g₀ r s x _
  refine (pow_le_pow_left₀ hnn hjensen 2).trans ?_
  refine (sq_intervalIntegral_le_intervalIntegral_sq _ hnormcont).trans_eq ?_
  exact intervalIntegral.integral_congr fun t _ => hpt t

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_pathIntegralCoeffField_le_sq
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ)
    (x : M) (Λ : ℝ)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((Φ t).toSection x)) ≤ Λ) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x
        ((pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x) ≤ Λ ^
          2 := by
  obtain ⟨hi, h⟩ := riemannianFiberNormSq_pathIntegralCoeffField_le_intervalIntegral
    g₀ r s Φ S hS hSI hjoint x
  refine h.trans ?_
  have hb := intervalIntegral.integral_mono_on zero_le_one hi
    (intervalIntegrable_const (c := Λ ^ 2)) (fun t ht => by
      have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsup t ht) 2
      rwa [Real.sq_sqrt (riemannianFiberNormSq_nonneg g₀ r s x _)] at hle)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hb

open DifferentialGeometry.Integral.Measure in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem tensorL2NormSq_pathIntegralCoeffField_le_intervalIntegral_normSq
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ) :
    IntervalIntegrable (fun t => ‖Φ t‖ ^ 2) volume 0 1 ∧
    ‖pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖Φ t‖ ^ 2 := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace ℝ := borel ℝ
  have : BorelSpace ℝ := ⟨rfl⟩
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g₀
  set Ξ := pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint with hΞ
  set F : ℝ → M → ℝ :=
    fun t x => riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((Φ t).toSection x) with hF
  have hnorm : ∀ V : SmoothCcTensor g₀ r s, ‖V‖ ^ 2 =
      ∫ x, riemannianFiberNormSq g₀ r s x (V.toSection x) ∂μ := by
    intro V
    rw [SmoothCcTensor.norm_def,
      show V.toFun = fun x => TensorRSSpace.toModel (V.toSection x) from rfl]
    exact tensorL2Norm_sq_eq_integral_riemannianFiberNormSq g₀ r s (fun x => V.toSection x)
  have hΦnormsq : ∀ t : ℝ, ‖Φ t‖ ^ 2 = ∫ x, F t x ∂μ := fun t => hnorm (Φ t)
  have hperx : ∀ x : M, riemannianFiberNormSq g₀ r s x (Ξ.toSection x) ≤
      ∫ t in (0 : ℝ)..1, F t x := fun x =>
    (riemannianFiberNormSq_pathIntegralCoeffField_le_intervalIntegral g₀ r s Φ S hS hSI hjoint x).2
  have hFcont : ContinuousOn (Function.uncurry F)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    joint_riemannianFiberNormSq_cont g₀ r s Φ (S := S)
      (by rwa [← Set.uIcc_of_le zero_le_one]) hjoint
  have huIoc : Set.uIoc (0:ℝ) 1 = Set.Ioc (0:ℝ) 1 := Set.uIoc_of_le zero_le_one
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0:ℝ) 1)).prod μ) := by
    conv_rhs => rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact (hFcont.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (Set.prod_mono (huIoc ▸ Set.Ioc_subset_Icc_self) (subset_refl _))
  constructor
  · rw [intervalIntegrable_iff]
    simp_rw [hΦnormsq]
    exact hint.integral_prod_left
  have hswap :
      ∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ
        = ∫ t in (0 : ℝ)..1, ∫ x, F t x ∂μ :=
    (MeasureTheory.intervalIntegral_integral_swap (μ := μ) (f := F) hint).symm
  have hΞle : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (Ξ.toSection x) ∂μ)
      ≤ ∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ := by
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun x =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r s x (Ξ.toSection x))
    · have hpr := hint.integral_prod_right
        (μ := volume.restrict (Set.uIoc (0:ℝ) 1)) (ν := μ)
      have heqfun : (fun x => ∫ t, Function.uncurry F (t, x)
            ∂(volume.restrict (Set.uIoc (0:ℝ) 1)))
          = fun x => ∫ t in (0 : ℝ)..1, F t x := by
        funext x
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← huIoc]
        rfl
      rw [heqfun] at hpr
      exact hpr
    · exact Filter.Eventually.of_forall hperx
  rw [hnorm Ξ]
  calc (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (Ξ.toSection x) ∂μ)
      ≤ ∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ := hΞle
    _ = ∫ t in (0 : ℝ)..1, ∫ x, F t x ∂μ := hswap
    _ = ∫ t in (0 : ℝ)..1, ‖Φ t‖ ^ 2 := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        rw [hΦnormsq t]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
/-- A finite family of tensor coefficients may have different ranks.
A uniform sum of their squared norms bounds the sum for their averages. -/
theorem sum_normSq_pathIntegralCoeffField_le
    (g : SmoothRiemannianMetric I M) {ι : Type*} (J : Finset ι) (r s : ι → ℕ)
    (Φ : ∀ i, ℝ → SmoothCcTensor g (r i) (s i))
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (h : ∀ i, JointlySmoothCcTensorFamily g (r i) (s i) S (Φ i))
    {B : ℝ} (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i ∈ J, ‖Φ i t‖ ^ 2 ≤ B) :
    ∑ i ∈ J, ‖pathIntegralCoeffField g (r i) (s i) (Φ i) S hS hSI (h i)‖ ^ 2 ≤ B := by
  have hi := fun i => tensorL2NormSq_pathIntegralCoeffField_le_intervalIntegral_normSq
    g (r i) (s i) (Φ i) S hS hSI (h i)
  refine (Finset.sum_le_sum fun i _ => (hi i).2).trans ?_
  rw [← intervalIntegral.integral_finsetSum (s := J)
    (f := fun i t => ‖Φ i t‖ ^ 2) (fun i _ => (hi i).1)]
  have hs : IntervalIntegrable (fun t => ∑ i ∈ J, ‖Φ i t‖ ^ 2) volume 0 1 := by
    convert IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) J
      (f := fun i t => ‖Φ i t‖ ^ 2) (fun i _ => (hi i).1) using 1
    funext t
    simp only [Finset.sum_apply]
  have hb' := intervalIntegral.integral_mono_on zero_le_one hs
    (intervalIntegrable_const (c := B)) hb
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hb'

end L2
end Integral
end DifferentialGeometry

end
