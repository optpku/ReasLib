/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.ManifoldComposition

noncomputable section

open Bundle Set Function ContinuousMap Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuous_of_riemannian_map_lipschitz [T3Space M] [T3Space N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {L : ℝ≥0}
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    Continuous f := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  exact continuous_of_riemannian_lipschitz h hf

def LipschitzDisk.postcompose (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : C(M, N)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (u : LipschitzDisk g) : LipschitzDisk h where
  map := f.comp u.map
  isLipschitz := by
    obtain ⟨V, hV⟩ := u.isLipschitz
    exact ⟨L * V, riemannian_lipschitz_comp g h hV hf⟩

def DiskCompetitor.postcompose (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : C(M, N)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (γ : DifferentialGeometry.Topology.freeLoop M) (u : DiskCompetitor g γ) :
    DiskCompetitor h (f.comp γ) := by
  refine ⟨u.1.postcompose g h f L hf, fun θ => ?_⟩
  exact congrArg f (u.2 θ)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [T3Space M]
  [J.Boundaryless] [T3Space N]

theorem leastSpanningArea_postcompose_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : C(M, N)) {L : ℝ≥0}
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {γ : freeLoop M} (hne : (spanningDiskAreas g γ).Nonempty) :
    leastSpanningArea h (f.comp γ) ≤ (L : ℝ) ^ 2 * leastSpanningArea g γ := by
  rw [← add_zero ((L : ℝ) ^ 2 * leastSpanningArea g γ)]
  apply le_mul_leastSpanningArea_add hne (sq_nonneg _)
  intro u
  rw [add_zero]
  obtain ⟨C, hC⟩ := u.1.isLipschitz
  exact (DiskCompetitor.postcompose g h f L hf γ u).leastSpanningArea_le.trans
    (riemannianDiskArea_comp_le g h hC hf)

end DifferentialGeometry.Geometry
