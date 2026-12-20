/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.GeodesicAnnulus

noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

def cylinderLift {Q : Type*} (H : ℝ × loopCircle → Q) (z : ℂ) : Q :=
  H (z.re, (z.im : loopCircle))

theorem cylinderProjection_lipschitz :
    LipschitzWith 1 (fun z : ℂ ↦ (z.re, (z.im : loopCircle))) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ?_ ?_
  · simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, Complex.sub_re] using
      Complex.abs_re_le_norm (z - w)
  · exact (loopCircle_projection_lipschitz.dist_le_mul _ _).trans (by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs,
        Complex.sub_im] using Complex.abs_im_le_norm (z - w))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*}
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ∞ M]

def cylinderArea (g : SmoothRiemannianMetric I M) (H : ℝ × loopCircle → M) : ℝ :=
  riemannianArea g (cylinderLift H) unitSquare

theorem cylinderLift_riemannian_lipschitz
    (g : SmoothRiemannianMetric I M) {H : ℝ × loopCircle → M} {K : ℝ≥0}
    (hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (K : ℝ≥0∞) * edist p q) :
    ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (cylinderLift H z) (cylinderLift H w) ≤ (C : ℝ≥0∞) * edist z w := by
  refine ⟨K, fun z w ↦ (hH _ _).trans ?_⟩
  exact mul_le_mul_right (by simpa using cylinderProjection_lipschitz z w) _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E] [CompactSpace M] [T3Space M]

theorem geodesicAnnulusArea_eq_cylinderArea
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ₀ γ₁ : loopCircle → M) :
    geodesicAnnulusArea g γ₀ γ₁ = cylinderArea g (geodesicAnnulus g γ₀ γ₁) := rfl

end DifferentialGeometry.Geometry
