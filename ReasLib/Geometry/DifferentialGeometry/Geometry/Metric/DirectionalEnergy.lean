/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Lipschitz.Rademacher

noncomputable section

open Bundle Manifold Filter Set MeasureTheory
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def directionalEnergyDensity (g : SmoothRiemannianMetric I M)
    (U : X → M) (V : X → X) (z : X) : ℝ :=
  g.inner (U z) (mfderiv 𝓘(ℝ, X) I U z (V z))
    (mfderiv 𝓘(ℝ, X) I U z (V z))

theorem directionalEnergyDensity_nonneg
    (g : SmoothRiemannianMetric I M) (U : X → M) (V : X → X) (z : X) :
    0 ≤ directionalEnergyDensity g U V z :=
  metric_inner_self_nonneg g (U z) _

variable [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ X]

theorem measurable_directionalEnergyDensity [MeasurableSpace X] [BorelSpace X]
    (g : SmoothRiemannianMetric I M) {U : X → M} (hU : Continuous U)
    {V : X → X} (hV : Measurable V) :
    Measurable (directionalEnergyDensity g U V) :=
  (measurable_inner_mfderiv g hU).comp (measurable_id.prodMk (hV.prodMk hV))

variable [T3Space M]

set_option backward.isDefEq.respectTransparency false in
theorem directionalEnergyDensity_le_of_lipschitz
    (g : SmoothRiemannianMetric I M) {U : X → M} {C : ℝ≥0}
    (hU : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (C : ℝ≥0∞) * edist x y)
    (V : X → X) (z : X) :
    directionalEnergyDensity g U V z ≤ ((C : ℝ) * ‖V z‖) ^ 2 := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, X) I U z
  · have h := sqrt_metric_mfderiv_le g hU hd (V z)
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg C.coe_nonneg (norm_nonneg (V z)))).mpr h
    rw [Real.sq_sqrt (metric_inner_self_nonneg g (U z) _)] at hsq
    exact hsq
  · simp only [directionalEnergyDensity,
      mfderiv_zero_of_not_mdifferentiableAt hd, zero_apply, map_zero]
    exact sq_nonneg _
theorem integrableOn_directionalEnergyDensity_of_lipschitz [MeasurableSpace X] [BorelSpace X]
    (g : SmoothRiemannianMetric I M) {U : X → M} {C : ℝ≥0}
    (hU : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (C : ℝ≥0∞) * edist x y)
    {V : X → X} (hV : Measurable V) (s : Set X) {μ : Measure X}
    [IsFiniteMeasure (μ.restrict s)] {B : ℝ≥0}
    (hbound : ∀ᵐ z ∂μ.restrict s, ‖V z‖ ≤ B) :
    IntegrableOn (directionalEnergyDensity g U V) s μ := by
  have hm := measurable_directionalEnergyDensity g
    (continuous_of_riemannian_lipschitz g hU) hV
  apply Integrable.mono' (integrable_const (((C : ℝ) * B) ^ 2)) hm.aestronglyMeasurable
  filter_upwards [hbound] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (directionalEnergyDensity_nonneg g U V z)]
  apply (directionalEnergyDensity_le_of_lipschitz g hU V z).trans
  exact pow_le_pow_left₀ (mul_nonneg C.coe_nonneg (norm_nonneg (V z)))
    (mul_le_mul_of_nonneg_left hz C.coe_nonneg) 2

end DifferentialGeometry.Geometry
