/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Lipschitz.Rademacher
import ReasLib.Analysis.BoundedVariation.Speed
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus

noncomputable section

open Filter Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The differential norm equals the right metric speed at each differentiability point. -/
theorem hasRightSpeedAt_riemannianCurveSpeed
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (ht : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI : PseudoEMetricSpace M := .ofRiemannianMetric I M
    HasRightSpeedAt γ (riemannianCurveSpeed g γ t) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have h := (tendsto_riemannianEDistOf_ray g ht 1).comp tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  simp only [Function.comp_apply, inv_inv, smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr hu')]
  rfl

theorem ae_hasRightSpeedAt_riemannianCurveSpeed
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI : PseudoEMetricSpace M := .ofRiemannianMetric I M
    ∀ᵐ t ∂volume, HasRightSpeedAt γ (riemannianCurveSpeed g γ t) t :=
  (ae_mdifferentiableAt_of_metric_lipschitz g hγ).mono fun _ ht ↦
    hasRightSpeedAt_riemannianCurveSpeed g ht

theorem aestronglyMeasurable_riemannianCurveSpeed
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y) :
    AEStronglyMeasurable (riemannianCurveSpeed g γ) volume := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have h : LipschitzWith C γ := hγ
  exact h.aestronglyMeasurable_speed (ae_hasRightSpeedAt_riemannianCurveSpeed g hγ)

set_option backward.isDefEq.respectTransparency false in
theorem riemannianCurveSpeed_le_of_lipschitz
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y) (t : ℝ) :
    riemannianCurveSpeed g γ t ≤ C := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · simpa only [riemannianCurveSpeed, norm_one, mul_one] using sqrt_metric_mfderiv_le g hγ hd 1
  · simp only [riemannianCurveSpeed, mfderiv_zero_of_not_mdifferentiableAt hd, zero_apply,
      map_zero, Real.sqrt_zero, NNReal.coe_nonneg]

theorem riemannianCurveELength_le_of_lipschitz
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y) (a b : ℝ) :
    riemannianCurveELength g γ a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) :=
  riemannianCurveELength_le g (fun t _ => riemannianCurveSpeed_le_of_lipschitz g hγ t)

theorem riemannianCurveELength_ne_top_of_lipschitz
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y) (a b : ℝ) :
    riemannianCurveELength g γ a b ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (riemannianCurveELength_le_of_lipschitz g hγ a b)

theorem integrableOn_riemannianCurveSpeed
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (s : Set ℝ) [IsFiniteMeasure (volume.restrict s)] :
    IntegrableOn (riemannianCurveSpeed g γ) s := by
  apply Integrable.mono' (integrable_const (C : ℝ))
    (aestronglyMeasurable_riemannianCurveSpeed g hγ).restrict
  exact Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (riemannianCurveSpeed_nonneg g γ t)]
    exact riemannianCurveSpeed_le_of_lipschitz g hγ t)

end DifferentialGeometry.Geometry
