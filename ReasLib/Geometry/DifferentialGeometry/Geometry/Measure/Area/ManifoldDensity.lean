/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.MeasurableDifferential
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.Riemannian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section

open Bundle Manifold DifferentialGeometry Filter
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def riemannianAreaDensity (g : SmoothRiemannianMetric I M) (u : ℂ → M) (z : ℂ) : ℝ :=
  tangentTwoJacobian g (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)

theorem riemannianAreaDensity_nonneg (g : SmoothRiemannianMetric I M)
    (u : ℂ → M) (z : ℂ) : 0 ≤ riemannianAreaDensity g u z :=
  tangentTwoJacobian_nonneg _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) {u : ℂ → M} {z : ℂ}
    (hu : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I u z) : riemannianAreaDensity g u z = 0 := by
  simp [riemannianAreaDensity, mfderiv_zero_of_not_mdifferentiableAt hu,
    tangentTwoJacobian]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem riemannianAreaDensity_const (g : SmoothRiemannianMetric I M)
    (q : M) (z : ℂ) : riemannianAreaDensity g (fun _ => q) z = 0 := by
  simp [riemannianAreaDensity, tangentTwoJacobian]

theorem riemannianAreaDensity_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (u : ℂ → M) (z : ℂ) :
    riemannianAreaDensity (scaleMetric c hc g) u z = c * riemannianAreaDensity g u z :=
  tangentTwoJacobian_scaleMetric _ _ _ _ _

theorem riemannianAreaDensity_congr (g : SmoothRiemannianMetric I M)
    {u v : ℂ → M} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    riemannianAreaDensity g u z = riemannianAreaDensity g v z := by
  unfold riemannianAreaDensity tangentTwoJacobian
  rw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

theorem tangentTwoJacobian_mono (g h : SmoothRiemannianMetric I M) {x : M}
    (hgh : ∀ v : TangentSpace I x, g.inner x v v ≤ h.inner x v v)
    (v w : TangentSpace I x) : tangentTwoJacobian g v w ≤ tangentTwoJacobian h v w := by
  have hh := tangentTwoJacobian_le_of_combinations h g (v := v) (w := w)
    (v' := v) (w' := w) (L := 1) zero_le_one (fun a b => by
      simpa only [one_mul] using Real.sqrt_le_sqrt (hgh (a • v + b • w)))
  simpa only [one_pow, one_mul] using hh

theorem riemannianAreaDensity_mono (g h : SmoothRiemannianMetric I M)
    (hgh : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ h.inner x v v)
    (u : ℂ → M) (z : ℂ) : riemannianAreaDensity g u z ≤ riemannianAreaDensity h u z :=
  tangentTwoJacobian_mono g h (hgh (u z)) _ _

theorem riemannianAreaDensity_metric_upper (g h : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ c * g.inner x v v)
    (u : ℂ → M) (z : ℂ) : riemannianAreaDensity h u z ≤ c * riemannianAreaDensity g u z := by
  rw [← riemannianAreaDensity_scaleMetric g c hc]
  apply riemannianAreaDensity_mono
  intro x v
  simpa only [scaleMetric_inner] using hgh x v

theorem riemannianAreaDensity_metric_lower (g h : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c)
    (hgh : ∀ (x : M) (v : TangentSpace I x), c * g.inner x v v ≤ h.inner x v v)
    (u : ℂ → M) (z : ℂ) : c * riemannianAreaDensity g u z ≤ riemannianAreaDensity h u z := by
  rw [← riemannianAreaDensity_scaleMetric g c hc]
  apply riemannianAreaDensity_mono
  intro x v
  simpa only [scaleMetric_inner] using hgh x v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuousOn_tangentTwoJacobian {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M}
    {v w : ∀ x, TangentSpace I (b x)} {s : Set X}
    (hv : ContinuousOn (fun x => TotalSpace.mk' E (b x) (v x)) s)
    (hw : ContinuousOn (fun x => TotalSpace.mk' E (b x) (w x)) s) :
    ContinuousOn (fun x => tangentTwoJacobian g (v x) (w x)) s := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  exact (((hv.inner_bundle hv).mul (hw.inner_bundle hw)).sub
    ((hv.inner_bundle hw).pow 2)).sqrt

theorem measurable_riemannianAreaDensity [FiniteDimensional ℝ E] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {u : ℂ → M} (hu : Continuous u) :
    Measurable (riemannianAreaDensity g u) := by
  have hm (v w : ℂ) : Measurable (fun z ↦ g.inner (u z)
      (mfderiv 𝓘(ℝ, ℂ) I u z v) (mfderiv 𝓘(ℝ, ℂ) I u z w)) :=
    (measurable_inner_mfderiv g hu).comp (measurable_id.prodMk
      (show Measurable (fun _ : ℂ ↦ (v, w)) from measurable_const))
  exact (((hm 1 1).mul (hm Complex.I Complex.I)).sub ((hm 1 Complex.I).pow_const 2)).sqrt

theorem riemannianAreaDensity_le_mfderiv_speeds
    (g : SmoothRiemannianMetric I M) (u : ℂ → M) (z : ℂ) :
    riemannianAreaDensity g u z ≤
      Real.sqrt (g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) *
      Real.sqrt (g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)) := by
  unfold riemannianAreaDensity
  exact tangentTwoJacobian_le g _ _

end DifferentialGeometry.Geometry
