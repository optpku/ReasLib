/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.CurveVariation.Length
import ReasLib.Topology.EMetricSpace.PeriodicVariation

noncomputable section

open Bundle Manifold Set DifferentialGeometry Function
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem riemannianCurveLength_unit_period (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (hp : Periodic γ 1) (a : ℝ) :
    riemannianCurveLength g γ a (a + 1) = riemannianCurveLength g γ 0 1 := by
  rw [riemannianCurveLength_eq_variation g hγ, riemannianCurveLength_eq_variation g hγ]
  apply congrArg ENNReal.toReal
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  exact hp.eVariationOn_period zero_lt_one a

theorem riemannianCurveLength_comp_monotone_lift (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {C D : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (hp : Periodic γ 1) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : Monotone ψ)
    (hdegree : ∀ t, ψ (t + 1) = ψ t + 1)
    (hcomp : ∀ x y, riemannianEDistOf g (γ (ψ x)) (γ (ψ y)) ≤ (D : ℝ≥0∞) * edist x y) :
    riemannianCurveLength g (γ ∘ ψ) 0 1 = riemannianCurveLength g γ 0 1 := by
  rw [riemannianCurveLength_eq_variation g (γ := γ ∘ ψ) hcomp, riemannianCurveLength_eq_variation g hγ]
  apply congrArg ENNReal.toReal
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  exact hp.eVariationOn_comp_of_monotone zero_lt_one zero_le_one hψ.continuousOn
    (hm.monotoneOn _) (by simpa using hdegree 0)

end DifferentialGeometry.Geometry
