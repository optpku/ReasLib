/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Batteries.Tactic.Alias
import ReasLib.Geometry.DifferentialGeometry.Geometry.Submanifold.IsometricImmersion
import ReasLib.Geometry.DifferentialGeometry.Geometry.Geodesic.Convex
import ReasLib.Geometry.DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry

section ExplicitData

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure GeodesicPreservingSoul
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) : Prop where
  nonempty : Nonempty N
  compactSpace : CompactSpace N
  connectedSpace : ConnectedSpace N
  boundaryless : BoundarylessManifold IN N
  isSmoothEmbedding : IsSmoothEmbedding IN I ∞ iota
  isometricImmersion : IsRiemannianIsometricImmersion gN gM iota
  totallyConvex : isTotallyConvex gM (Set.range iota)
  preservesGeodesics : preservesGeodesics gN gM iota

structure Soul
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) : Prop where
  nonempty : Nonempty N
  compactSpace : CompactSpace N
  connectedSpace : ConnectedSpace N
  boundaryless : BoundarylessManifold IN N
  isSmoothEmbedding : IsSmoothEmbedding IN I ∞ iota
  isometricImmersion : IsRiemannianIsometricImmersion gN gM iota
  totallyConvex : isTotallyConvex gM (Set.range iota)
  vanishingSecondFundamentalForm :
    isometricImmersion.hasVanishingSecondFundamentalForm

end ExplicitData

def isSoul {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (S : Set M) : Prop :=
  ∃ (d : ℕ) (c : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
    letI := c
    ∃ (m : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ S),
      letI := m
      ∃ gS : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) S,
        Soul gS g (Subtype.val : S → M)

end DifferentialGeometry.Geometry
