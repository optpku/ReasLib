/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Weighted
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianMeasure_lintegral_eq_chartLocalMeasure_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) (α : M)
    {F : M → ℝ≥0∞} (hF : Measurable F) (hFc : HasCompactSupport F)
    (hFs : ∀ x, x ∉ (chartAt H α).source → F x = 0) :
    (∫⁻ x, F x ∂(riemannianMeasure (I := I) g ρ)) =
      ∫⁻ x, F x ∂(chartLocalMeasure (I := I) g α) := by
  exact riemannianMeasure_lintegral_eq_chartLocalMeasure_of_countable g ρ hρ α hF
    (ρ.locallyFinite.finite_nonempty_inter_compact hFc).countable hFs

@[deprecated_arg hK _hK (since := "2026-12-15")]
theorem riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M}
    (_hK : IsCompact K) (hKs : K ⊆ (chartAt H α).source) :
    (riemannianVolumeMeasure (I := I) (M := M) g).restrict K =
      (chartLocalMeasure (I := I) g α).restrict K := by
  rw [← riemannianVolumeMeasure_restrict_chartSource g α,
    Measure.restrict_restrict_of_subset hKs]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Sobolev.Chart

private theorem chartRestriction_bound (g : SmoothRiemannianMetric I M) (α : M) {Ω : Set EuStd}
    (hΩc : IsCompact (closure Ω)) (hΩs : closure Ω ⊆ chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 < C ∧ volume.restrict Ω ≤ ENNReal.ofReal C •
      (euclideanChartMeasure g α).restrict (chartTargetEuclid (I := I) α) := by
  obtain ⟨C, hC, hb⟩ := volume_restrict_le_smul_euclideanChartMeasure g α hΩc hΩs
  exact ⟨C, hC, (Measure.restrict_mono_set _ subset_closure).trans hb⟩

/-- Almost-everywhere statements pull back on the whole chart target. -/
theorem ae_chartInverseEuclidean [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {P : M → Prop}
    (hP : ∀ᵐ x ∂riemannianVolumeMeasure I M g, P x) :
    ∀ᵐ z ∂volume.restrict (chartTargetEuclid (I := I) α), P (chartInverseEuclidean (I := I) α z) :=
  (measurePreserving_chartTargetEuclid (I := I) α).quasiMeasurePreserving.ae
    (DifferentialGeometry.Geometry.Measure.ae_extChartAt_symm_of_riemannianVolumeMeasure g α hP)

@[deprecated_arg hΩ _hΩ (since := "2026-12-15"),
  deprecated_arg hΩc _hΩc (since := "2026-12-15")]
theorem ae_chartInverse_of_ae
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {Ω : Set EuStd}
    (_hΩ : MeasurableSet Ω) (_hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' (extChartAt I α).target)
    {P : M → Prop} (hP : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g), P x) :
    ∀ᵐ z ∂(volume.restrict Ω),
      P ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) := by
  exact (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set _ (subset_closure.trans hΩs))).ae_le
    (ae_chartInverseEuclidean g α hP)

@[deprecated_arg hΩ _hΩ (since := "2026-12-15")]
def chartRestrictionLp
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {Ω : Set EuStd}
    (_hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' (extChartAt I α).target)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ p (volume.restrict Ω) := by
  let h := chartRestriction_bound g α hΩc hΩs
  exact (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h.choose_spec.2).comp
    (chartWeightedPullback g α)

theorem chartRestrictionLp_coeFn
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' (extChartAt I α).target)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : Lp ℝ p (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (chartRestrictionLp g α hΩ hΩc hΩs p U : EuStd → ℝ) =ᵐ[volume.restrict Ω]
      fun z => U ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) := by
  let h := chartRestriction_bound g α hΩc hΩs
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h.choose_spec.2
    (chartWeightedPullback g α U)).trans
    ((Measure.absolutelyContinuous_of_le_smul h.choose_spec.2).ae_eq
      (chartWeightedPullback_coeFn g α U))

end DifferentialGeometry.Integral.Measure
