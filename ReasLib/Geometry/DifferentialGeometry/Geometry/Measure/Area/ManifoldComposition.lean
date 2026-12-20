/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.ManifoldLipschitz

noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem riemannian_lipschitz_comp {X : Type*} [PseudoEMetricSpace X]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : X → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (x y : X) : riemannianEDistOf h ((f ∘ u) x) ((f ∘ u) y) ≤
      (↑(L * C) : ℝ≥0∞) * edist x y := by
  apply (hf (u x) (u y)).trans
  calc
    (L : ℝ≥0∞) * riemannianEDistOf g (u x) (u y) ≤
        (L : ℝ≥0∞) * ((C : ℝ≥0∞) * edist x y) := by gcongr; exact hu x y
    _ = (↑(L * C) : ℝ≥0∞) * edist x y := by simp only [ENNReal.coe_mul, mul_assoc]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [T3Space M] [J.Boundaryless] [T3Space N]

set_option backward.isDefEq.respectTransparency false in

theorem riemannianAreaDensity_comp_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : ℂ → M} {f : M → N} {z : ℂ} {L : ℝ≥0}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) J (f ∘ u) z)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    riemannianAreaDensity h (f ∘ u) z ≤ (L : ℝ) ^ 2 * riemannianAreaDensity g u z := by
  apply tangentTwoJacobian_le_of_combinations g h L.coe_nonneg
  intro a b
  have hb := metric_differential_le_of_edist_le g h hu hcomp (fun y => hf (u z) (u y))
    (a • (1 : ℂ) + b • Complex.I)
  simpa only [map_add, map_smul] using hb

theorem ae_riemannianAreaDensity_comp_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : ℂ → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∀ᵐ z ∂volume, riemannianAreaDensity h (f ∘ u) z ≤
      (L : ℝ) ^ 2 * riemannianAreaDensity g u z := by
  filter_upwards [ae_mdifferentiableAt_of_metric_lipschitz (μ := volume) g hu,
    ae_mdifferentiableAt_of_metric_lipschitz (μ := volume) h (riemannian_lipschitz_comp g h hu hf)] with z hz hcomp
  exact riemannianAreaDensity_comp_le g h hz hcomp hf

theorem riemannianArea_comp_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : ℂ → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (s : Set ℂ) [IsFiniteMeasure (volume.restrict s)] :
    riemannianArea h (f ∘ u) s ≤ (L : ℝ) ^ 2 * riemannianArea g u s := by
  have hi := integral_mono_ae
    (integrableOn_riemannianAreaDensity_of_lipschitz h (riemannian_lipschitz_comp g h hu hf) s)
    ((integrableOn_riemannianAreaDensity_of_lipschitz g hu s).const_mul ((L : ℝ) ^ 2))
    (ae_restrict_of_ae (ae_riemannianAreaDensity_comp_le g h hu hf))
  simpa only [integral_const_mul, riemannianArea] using hi

local instance : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne

theorem riemannianDiskArea_comp_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : closedDisk → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    riemannianDiskArea h (f ∘ u) ≤ (L : ℝ) ^ 2 * riemannianDiskArea g u :=
  riemannianArea_comp_le g h (diskExtension_riemannian_lipschitz g hu) hf _

end DifferentialGeometry.Geometry
