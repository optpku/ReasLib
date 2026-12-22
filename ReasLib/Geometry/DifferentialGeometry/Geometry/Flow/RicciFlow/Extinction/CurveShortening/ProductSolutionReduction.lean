/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCoveringMap
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCoveringDerivative
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveFieldRegularity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveSmoothLift
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem uniqueMDiffWithinAt_of_mem_Ico_or_Icc {s u t : ℝ} {J : Set ℝ} (hsu : s < u)
    (hJ : J = Ico s u ∨ J = Icc s u) (ht : t ∈ J) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t := by
  have h : UniqueDiffWithinAt ℝ J t := by
    rcases hJ with rfl | rfl
    · exact uniqueDiffOn_Ico s u t ht
    · exact uniqueDiffOn_Icc hsu t ht
  exact h.uniqueMDiffWithinAt

namespace ProductCurve

omit [CompleteSpace E] in
theorem map_isSolutionOn_of_frontiers
    (A : QuotientProductAtlas I M) [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (c : ProductCurve M) {J : Set ℝ}
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t)
    (hc : c.IsSolutionOn g lambda J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (g t) lambda hlambda) J := by
  let := A.charts
  let := A.smoothManifold
  exact c.map_isSolutionOn_of_isSolutionOn A g lambda hlambda huniq hc hU

omit [CompleteSpace E] in
theorem isSolutionOn_of_map_isSolutionOn_of_coverSmoothLift
    (A : QuotientProductAtlas I M) [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (c : ProductCurve M) {J : Set ℝ}
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J))
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t)
    (hm : letI := A.charts
      letI := A.smoothManifold
      c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
        (fun t => quotientProductMetric A (g t) lambda hlambda) J) :
    c.IsSolutionOn g lambda J := by
  let := A.charts
  let := A.smoothManifold
  have hc : c.SmoothOn (I := I) J := (c.coverSmoothLift_of_continuousOn_height A J hyc) hm.smooth
  refine ⟨hc, (c.map_immersedOn_iff A hc).mp hm.immersed, ?_⟩
  intro x t ht
  have h1 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
      (c.coverLift x t) (c.velocity (I := I) J x t) =
      c.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t :=
    (c.map_velocity_eq A J hc x t ht (huniq t ht)).symm
  have h2 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
      (c.coverLift x t) (c.curvatureVector (I := I) g lambda x t) =
      c.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t :=
    (c.map_curvatureVector_eq A g lambda hlambda hc hU x t ht).trans
      (hm.equation x t ht).symm
  exact (A.cover_derivative_bijective (c.coverLift x t)).injective (h1.trans h2.symm)

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
