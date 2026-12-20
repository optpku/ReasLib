/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartPartialBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.CovariantComponentBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartFormLowerOrder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Pushforward
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Sobolev.Euclidean

lemma eLpNorm_add_add_sub_le
    {β : Type*} [MeasurableSpace β] {ν : Measure β} {a b c : β → ℝ} :
    eLpNorm (fun y => a y + b y - c y) 2 ν ≤
      eLpNorm a 2 ν + eLpNorm b 2 ν + eLpNorm c 2 ν := by
  exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    (add_le_add (eLpNorm_add_le (by norm_num)) le_rfl)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_contDiff_of_contDiff
    {u : EuclN → ℝ} (hu : ContDiff ℝ ∞ u) (k : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (euclidPartial (E := E) k u) := by
  exact (hu.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma localizedTensorChartComponent_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (S : SmoothCcTensor g r s) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (localizedTensorChartComponent g r s α χ Idx Jdx S) := by
  exact contDiff_chartPushedRaw
    (localizedTensorScalar_contMDiff g r s α χ.contMDiff hs Idx Jdx S)
    ((tsupport_smul_subset_left (χ : M → ℝ)
      (tensorChartComponentRaw g r s S α Idx Jdx)).trans hs)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma chosenWeakPartialOrZero_localizedTensorChartComponent_ae_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (S : SmoothCcTensor g r s) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero 2 k (localizedTensorChartComponent g r s α χ Idx Jdx S)
        (chartTargetEuclid (I := I) α) =ᵐ[chartLebesgueMeasure (I := I) α]
      euclidPartial (E := E) k (localizedTensorChartComponent g r s α χ Idx Jdx S) := by
  have hc : HasCompactSupport (localizedTensorChartComponent g r s α χ Idx Jdx S) :=
    hasCompactSupport_chartPushedRaw
      ((tsupport_smul_subset_left (χ : M → ℝ)
        (tensorChartComponentRaw g r s S α Idx Jdx)).trans hs)
  exact chosenWeakPartial_smooth_compact_ae_eq (by norm_num)
    (chartTargetEuclid_isOpen (I := I) α)
    (localizedTensorChartComponent_contDiff g r s α χ hs S Idx Jdx) hc k

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The principal part is a localized component of the next tensor rank.
The other two terms differentiate the weight and correct the moving frame. -/
theorem euclidPartial_localizedTensorChartComponent_eq_three_terms
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (S : SmoothCcTensor g r s) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) α) :
    euclidPartial (E := E) k (localizedTensorChartComponent g r s α χ Idx Jdx S) y =
      localizedTensorChartComponent g r (s + 1) α χ Idx (Fin.cons k Jdx) (covGrad g r s S) y +
        euclidPartial (E := E) k (chartPushedRaw I α χ) y *
          chartPushedRaw I α (tensorChartComponentRaw g r s S α Idx Jdx) y -
        chartPushedRaw I α χ y * covDerivLowerOrderTerm g r s S α k Idx Jdx y := by
  have hd := (contDiff_chartPushedRaw χ.contMDiff hs).differentiable (by simp)
  have he := covDerivComponent_eq_euclidPartial_add_lowerOrder g r s S α k Idx Jdx hy
  rw [tensorChartComponentProjection_covDeriv_eq_covGrad g r s S α k Idx Jdx hy] at he
  rw [euclidPartial_localizedTensorChartComponent g r s S α χ Idx Jdx k hy (hd y),
    localizedTensorChartComponent_apply]
  dsimp only
  rw [chartPushedRaw_apply_of_mem α
      (tensorChartComponentRaw g r (s + 1) (covGrad g r s S) α Idx (Fin.cons k Jdx)) hy, he,
    mul_add, add_right_comm, add_sub_cancel_right, add_comm]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
/-- An H¹ estimate uniform in the tensor and both component indices. The only
geometric assumption on the smooth weight is subordination to the chart. -/
theorem exists_const_sum_eLpNorm_localized_partial_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensorH1 g r s)
      (Idx : Fin r → Fin (Module.finrank ℝ E)) (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      ∑ k : Fin (Module.finrank ℝ E),
        eLpNorm (chosenWeakPartialOrZero 2 k
          (localizedTensorChartComponent g r s α χ Idx Jdx S.toCcTensor)
          (chartTargetEuclid (I := I) α)) 2 (chartLebesgueMeasure (I := I) α)
          ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  let μ := chartLebesgueMeasure (I := I) α
  let J := SmoothCcTensorH1 g r s × TensorCompIdx (E := E) r s
  let A : J → ℝ≥0∞ := fun i => (‖i.1‖₊ : ℝ≥0∞)
  let B := ENNReal.HasPolynomialBound (fun _ => 1) A
  let w := chartPushedRaw I α χ
  let G := fun (k : Fin (Module.finrank ℝ E)) (i : J) =>
    localizedTensorChartComponent g r (s + 1) α χ i.2.1 (Fin.cons k i.2.2)
      (covGrad g r s i.1.toCcTensor)
  let X := fun (k : Fin (Module.finrank ℝ E)) (i : J) y =>
    euclidPartial (E := E) k w y *
      chartPushedRaw I α (tensorChartComponentRaw g r s i.1.toCcTensor α i.2.1 i.2.2) y
  let L := fun (k : Fin (Module.finrank ℝ E)) (i : J) y =>
    w y * covDerivLowerOrderTerm g r s i.1.toCcTensor α k i.2.1 i.2.2 y
  have hg : B (fun i => ∑ k, eLpNorm (G k i) 2 μ) := by
    obtain ⟨C, hC, h⟩ := localizedTensorChartComponent_eLpNorm_le_uniform g r (s + 1) α χ hs
    refine ENNReal.HasPolynomialBound.sum _ (fun k _ => ?_) (fun _ => le_rfl)
    refine ENNReal.HasPolynomialBound.of_uniform hC fun i =>
      (h (covGrad g r s i.1.toCcTensor) i.2.1 (Fin.cons k i.2.2)).trans (mul_le_mul' le_rfl ?_)
    simpa only [A, ofReal_norm, enorm_eq_nnnorm] using
      ENNReal.ofReal_le_ofReal (norm_covGrad_toCcTensor_le g r s i.1)
  have hx : B (fun i => ∑ k, eLpNorm (X k i) 2 μ) := by
    refine ENNReal.HasPolynomialBound.sum _ (fun k _ => ?_) (fun _ => le_rfl)
    have hd := euclidPartial_contDiff_of_contDiff (E := E) (contDiff_chartPushedRaw χ.contMDiff hs) k
    obtain ⟨C, hC, h⟩ := eLpNorm_chartWeight_mul_raw_le_uniform g r s α
      (isClosed_tsupport _).isCompact hs hd.continuous.continuousOn (fun y hy => by
        rw [euclidPartial_def, fderiv_of_notMem_tsupport ℝ
          (fun h => hy (tsupport_chartPushedRaw_subset_image (I := I) hs h))]
        rfl)
    exact ENNReal.HasPolynomialBound.of_uniform hC fun i =>
      (h i.1.toCcTensor i.2.1 i.2.2).trans (mul_le_mul' le_rfl i.1.ofReal_tensorL2Norm_le)
  have hl : B (fun i => ∑ k, eLpNorm (L k i) 2 μ) := by
    obtain ⟨D, hD, hd⟩ := localizedTensorChartComponent_eLpNorm_le_uniform g r s α χ hs
    obtain ⟨C, hC, h⟩ := exists_const_sum_eLpNorm_localized_lowerOrder_le g r s α χ
      (image_toEuclidean_extChartAt_tsupport_compact (I := I) hs)
      (image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid (I := I) hs)
      (fun S p => localizedTensorChartComponent g r s α χ p.1 p.2 S)
      (fun S p y _ => congrFun (localizedTensorChartComponent_apply g r s α χ p.1 p.2 S) y)
      (fun S p y hy => by
        rw [localizedTensorChartComponent_apply]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport
          (f := chartPushedRaw I α χ) (fun h => hy (tsupport_chartPushedRaw_subset_image (I := I) hs h)), zero_mul])
      hD (fun S p => hd S p.1 p.2)
    exact ENNReal.HasPolynomialBound.of_uniform hC fun i => h i.1 i.2.1 i.2.2
  obtain ⟨C, hC, h⟩ := ((hg.add hx (fun _ => le_rfl)).add hl (fun _ => le_rfl)).uniform
  refine ⟨C, hC, fun S Idx Jdx => ?_⟩
  let i : J := (S, Idx, Jdx)
  refine le_trans ?_ (h i)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans ?_ (eLpNorm_add_add_sub_le (ν := μ) (a := G k i) (b := X k i) (c := L k i))
  refine le_of_eq (eLpNorm_congr_ae
    ((chosenWeakPartialOrZero_localizedTensorChartComponent_ae_eq g r s α χ hs
      S.toCcTensor Idx Jdx k).trans ?_))
  filter_upwards [ae_restrict_mem (chartTargetEuclid_measurableSet (I := I) α)] with y hy
  exact euclidPartial_localizedTensorChartComponent_eq_three_terms g r s α χ hs
    S.toCcTensor Idx Jdx k hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem exists_const_sum_eLpNorm_chosenWeakPartialOrZero_tensorChartComponent_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensorH1 g r s)
      (Idx : Fin r → Fin (Module.finrank ℝ E))
      (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      ∑ k : Fin (Module.finrank ℝ E),
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 k
            (tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α)) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  exact exists_const_sum_eLpNorm_localized_partial_le g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
