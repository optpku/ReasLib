/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.CurveLength.Basic

noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory Filter
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T3Space M]

variable [FiniteDimensional ℝ E]

/-- On a boundaryless manifold, Lipschitz curves have the same extended length
whether computed by variation or by integrating the norm of the differential. -/
theorem riemannianCurveVariation_eq_elength (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (a b : ℝ) : riemannianCurveVariation g γ a b = riemannianCurveELength g γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have h : LipschitzWith C γ := hγ
  change eVariationOn γ (Icc a b) = _
  rcases le_or_gt a b with hab | hba
  · rw [h.eVariationOn_Icc_eq_integral_speed (ae_hasRightSpeedAt_riemannianCurveSpeed g hγ) hab,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← riemannianCurveLength_eq_integral g hγ, riemannianCurveLength,
      ENNReal.ofReal_toReal (riemannianCurveELength_ne_top_of_lipschitz g hγ a b)]
  · simp [riemannianCurveELength_eq_lintegral, Icc_eq_empty_of_lt hba]

theorem riemannianCurveLength_eq_variation (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (a b : ℝ) : riemannianCurveLength g γ a b = (riemannianCurveVariation g γ a b).toReal := by
  rw [riemannianCurveVariation_eq_elength g hγ, riemannianCurveLength]

theorem riemannianDistance_le_curveLength (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    {a b : ℝ} (hab : a ≤ b) :
    (riemannianEDistOf g (γ a) (γ b)).toReal ≤ riemannianCurveLength g γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have h : LipschitzWith C γ := hγ
  rw [riemannianCurveLength_eq_variation g hγ]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by finiteness)
    h.lipschitzOnWith.eVariationOn_Icc_le)
    (eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))

end DifferentialGeometry.Geometry
