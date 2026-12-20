/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DistancePullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossVolumeNaturality

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

variable [FiniteDimensional ℝ E] [T2Space M]

theorem preimage_riemannianBallOf_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (r : ℝ) :
    (Phi : M → N) ⁻¹' riemannianBallOf (I := J) g (Phi x) r =
      riemannianBallOf (I := I) (Diffeomorph.pullbackMetricCross g Phi) x r := by
  ext y
  change (riemannianEDistOf (I := J) g (Phi x) (Phi y) < ENNReal.ofReal r) ↔
    (riemannianEDistOf (I := I) (Diffeomorph.pullbackMetricCross g Phi) x y <
      ENNReal.ofReal r)
  rw [riemannianEDistOf_pullbackMetricCross]

theorem image_riemannianBallOf_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (r : ℝ) :
    (Phi : M → N) ''
        riemannianBallOf (I := I) (Diffeomorph.pullbackMetricCross g Phi) x r =
      riemannianBallOf (I := J) g (Phi x) r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change riemannianEDistOf (I := J) g (Phi x) (Phi z) < ENNReal.ofReal r
    rw [← riemannianEDistOf_pullbackMetricCross]
    exact hz
  · intro hy
    refine ⟨Phi.symm y, ?_, Phi.apply_symm_apply y⟩
    change riemannianEDistOf (I := I) (Diffeomorph.pullbackMetricCross g Phi)
      x (Phi.symm y) < ENNReal.ofReal r
    rw [riemannianEDistOf_pullbackMetricCross, Phi.apply_symm_apply]
    exact hy

section Volume

variable [I.Boundaryless] [FiniteDimensional ℝ F] [CompleteSpace E] [CompleteSpace F]
  [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]

private local instance crossModelBallMeasurableM : MeasurableSpace M := borel M
private local instance crossModelBallBorelM : BorelSpace M := ⟨rfl⟩
private local instance crossModelBallMeasurableN : MeasurableSpace N := borel N
private local instance crossModelBallBorelN : BorelSpace N := ⟨rfl⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem riemannianBallOf_volume_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (r : ℝ) :
    riemannianVolumeMeasure (I := I) (M := M)
        (Diffeomorph.pullbackMetricCross g Phi)
        (riemannianBallOf (I := I) (Diffeomorph.pullbackMetricCross g Phi) x r) =
      riemannianVolumeMeasure (I := J) (M := N) g
        (riemannianBallOf (I := J) g (Phi x) r) := by
  have hPhi : MeasurableEmbedding (Phi : M → N) :=
    Phi.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hvolume :=
    (volumeMeasurePreserving_pullbackMetricCross g Phi).measure_preimage_emb hPhi
      (riemannianBallOf (I := J) g (Phi x) r)
  rw [preimage_riemannianBallOf_pullbackMetricCross] at hvolume
  exact hvolume

end Volume

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
