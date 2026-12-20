/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Basic

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section ExplicitNormBound

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem eLpNorm_weighted_contDiffOn_mul_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {w : EuclN → ℝ}
    (hw_zero : ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ K → w y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (fun y => c y * w y) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C *
          eLpNorm w 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := by
  obtain ⟨C, hC, h⟩ := hK_compact.exists_eLpNorm_smul_le_of_ae_zero_off
    (E := ℝ) hK_compact.measurableSet (hc.continuousOn.mono hK_in)
  exact ⟨C, hC.le, h _ 2 w hw_zero⟩

theorem eLpNorm_weighted_contDiffOn_mul_le_uniform
    (g : SmoothRiemannianMetric I M) (α : M)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : EuclN → ℝ,
        MemLp w 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) →
        (∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)), y ∉ K → w y = 0) →
        eLpNorm (fun y => c y * w y) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal C *
            eLpNorm w 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by
  obtain ⟨C, hC, h⟩ := hK_compact.exists_eLpNorm_smul_le_of_ae_zero_off
    (E := ℝ) hK_compact.measurableSet (hc.continuousOn.mono hK_in)
  exact ⟨C, hC.le, fun w _ hw => h _ 2 w hw⟩

end ExplicitNormBound

/-- Weighted measure on the chart target used in the energy estimates. -/
abbrev chartEnergyMeasure (g : SmoothRiemannianMetric I M) (α : M) : Measure EuclN :=
  (chartPulledWeightedMeasure (I := I) g α).restrict (chartTargetEuclid (I := I) α)

/-- Bound the family on the compact support of the partition. The inputs can
have larger supports. Only the output needs to vanish outside the partition. -/
def ChartELpBound {J : Type*} (g : SmoothRiemannianMetric I M) (α : M)
    (A : J → ℝ≥0∞) (f : J → EuclN → ℝ) : Prop :=
  ENNReal.HasPolynomialBound (fun _ => 1) A
    (fun i => eLpNorm (f i) 2 ((chartEnergyMeasure g α).restrict (chartCutoffSupport (I := I) α)))

namespace ChartELpBound

variable {J : Type*} (g : SmoothRiemannianMetric I M) (α : M) (A : J → ℝ≥0∞)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem closed : IsClosedUnderSmoothLinearCombinations (chartTargetEuclid (I := I) α)
    (ChartELpBound g α A) :=
  IsClosedUnderSmoothLinearCombinations.eLpNorm (chartEnergyMeasure g α)
    (chartCutoffSupport_isCompact (I := I) α) (chartCutoffSupport_measurableSet (I := I) α)
    (chartCutoffSupport_subset_target (I := I) α) (p := 2) (by norm_num)
    (w := fun _ => 1) (fun _ => le_rfl) A

theorem indicator : IsClosedUnderIndicator (chartCutoffSupport (I := I) α) (ChartELpBound g α A) :=
  IsClosedUnderIndicator.eLpNorm ((chartEnergyMeasure g α).restrict (chartCutoffSupport (I := I) α))
    (chartCutoffSupport_measurableSet (I := I) α).nullMeasurableSet 2 (fun _ => 1) A

variable {g α A} {f : J → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}

omit [CompactSpace M] in
theorem of_le (h : ∀ i, eLpNorm (f i) 2 (chartEnergyMeasure g α) ≤ A i) :
    ChartELpBound g α A f :=
  ENNReal.HasPolynomialBound.of_le fun i =>
    (eLpNorm_mono_measure (f i) Measure.restrict_le_self).trans (h i)

theorem uniform (hf : ChartELpBound g α A f)
    (hz : ∀ i, ∀ᵐ x ∂chartEnergyMeasure g α, x ∉ chartCutoffSupport (I := I) α → f i x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      eLpNorm (f i) 2 (chartEnergyMeasure g α) ≤ ENNReal.ofReal C * A i := by
  obtain ⟨C, hC, h⟩ := ENNReal.HasPolynomialBound.uniform hf
  refine ⟨C, hC, fun i => ?_⟩
  rw [eLpNorm_eq_restrict_of_ae_zero_off
    (chartCutoffSupport_measurableSet (I := I) α).nullMeasurableSet (hz i)]
  exact h i

end ChartELpBound

section Limits

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) g r s) (α : M)

def crossLeftLimitELpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r (s + 1),
    eLpNorm (crossLeftLimitComponent g r s i α P : EuclN → ℝ) 2 (chartEnergyMeasure g α)

def crossRightLimitELpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s,
    eLpNorm (crossRightLimitComponent g r s i α P : EuclN → ℝ) 2 (chartEnergyMeasure g α)

def partialLimitELpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s, ∑ k : Fin (Module.finrank ℝ E),
    eLpNorm (partialLpLimit g r s i α P k : EuclN → ℝ) 2 (chartEnergyMeasure g α)

def componentLimitELpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s,
    eLpNorm (componentLpLimit g r s i α P : EuclN → ℝ) 2 (chartEnergyMeasure g α)

def cutoffPartialLimitELpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s, ∑ k : Fin (Module.finrank ℝ E),
    eLpNorm (cutoffPartialLpLimit g r s i α P k : EuclN → ℝ) 2 (chartEnergyMeasure g α)

/-- The six input norms in the weighted right-hand side bound. -/
def eigenvectorChartRHSELpControl (P₀ : TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
  eLpNorm (eigenvectorChartComponentFun g r s i α P₀) 2 (chartEnergyMeasure g α) +
    crossLeftLimitELpNormSum g r s i α + crossRightLimitELpNormSum g r s i α +
    partialLimitELpNormSum g r s i α + componentLimitELpNormSum g r s i α +
    cutoffPartialLimitELpNormSum g r s i α

end Limits

namespace ChartELpBound

private theorem summand_le {ι : Type*} [Fintype ι] (f : ι → ℝ≥0∞) (k : ι) :
    f k ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ k)

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {α : M}
  {A : TensorEigenIdx (I := I) g r s → ℝ≥0∞}

omit [CompleteSpace E]

theorem crossLeftLimitComponent_of_le (h : ∀ i, crossLeftLimitELpNormSum g r s i α ≤ A i)
    (P : TensorCompIdx (E := E) r (s + 1)) :
    ChartELpBound g α A (fun i => (crossLeftLimitComponent g r s i α P : EuclN → ℝ)) := by
  refine ChartELpBound.of_le fun i => le_trans ?_ (h i)
  unfold crossLeftLimitELpNormSum
  exact summand_le (fun P =>
    eLpNorm (crossLeftLimitComponent g r s i α P : EuclN → ℝ) 2 (chartEnergyMeasure g α)) P

theorem crossRightLimitComponent_of_le (h : ∀ i, crossRightLimitELpNormSum g r s i α ≤ A i)
    (P : TensorCompIdx (E := E) r s) :
    ChartELpBound g α A (fun i => (crossRightLimitComponent g r s i α P : EuclN → ℝ)) := by
  refine ChartELpBound.of_le fun i => le_trans ?_ (h i)
  unfold crossRightLimitELpNormSum
  exact summand_le (fun P =>
    eLpNorm (crossRightLimitComponent g r s i α P : EuclN → ℝ) 2 (chartEnergyMeasure g α)) P

theorem partialLpLimit_of_le (h : ∀ i, partialLimitELpNormSum g r s i α ≤ A i)
    (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :
    ChartELpBound g α A (fun i => (partialLpLimit g r s i α P k : EuclN → ℝ)) := by
  refine ChartELpBound.of_le fun i => le_trans ?_ (h i)
  unfold partialLimitELpNormSum
  let N (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :=
    eLpNorm (partialLpLimit g r s i α P k : EuclN → ℝ) 2 (chartEnergyMeasure g α)
  exact (summand_le (N P) k).trans (summand_le (fun P => ∑ k, N P k) P)

theorem componentLpLimit_of_le (h : ∀ i, componentLimitELpNormSum g r s i α ≤ A i)
    (P : TensorCompIdx (E := E) r s) :
    ChartELpBound g α A (fun i => (componentLpLimit g r s i α P : EuclN → ℝ)) := by
  refine ChartELpBound.of_le fun i => le_trans ?_ (h i)
  unfold componentLimitELpNormSum
  exact summand_le (fun P =>
    eLpNorm (componentLpLimit g r s i α P : EuclN → ℝ) 2 (chartEnergyMeasure g α)) P

theorem cutoffPartialLpLimit_of_le (h : ∀ i, cutoffPartialLimitELpNormSum g r s i α ≤ A i)
    (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :
    ChartELpBound g α A (fun i => (cutoffPartialLpLimit g r s i α P k : EuclN → ℝ)) := by
  refine ChartELpBound.of_le fun i => le_trans ?_ (h i)
  unfold cutoffPartialLimitELpNormSum
  let N (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :=
    eLpNorm (cutoffPartialLpLimit g r s i α P k : EuclN → ℝ) 2 (chartEnergyMeasure g α)
  exact (summand_le (N P) k).trans (summand_le (fun P => ∑ k, N P k) P)

end ChartELpBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
