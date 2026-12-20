/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Neck.SpatialClosedNeckTube
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleFactor
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderClosing

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.DoubleCylinder
  (nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs)

universe u

theorem exists_spatial_neck_sphereTwoTimesCircle_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
          (g : SmoothRiemannianMetric I3 M),
          DifferentialGeometry.Topology.Manifold.SmoothOrientation I3 M →
          (∀ x : M, Nonempty (SpatialNeck g eps x)) →
          Nonempty (Diffeomorph I3 ((𝓡 2).prod (𝓡 1)) M
            DifferentialGeometry.Topology.SphereTwoTimesCircle ∞) := by
  obtain ⟨eta, heta, htubes⟩ := exists_spatial_neck_two_cylinders_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g o hall
  let p : M := Classical.choice inferInstance
  obtain ⟨initial⟩ := hall p
  obtain ⟨P, A, η, κ, hP, hA, hlower, hzero, hone, hmeet, hcover⟩ :=
    htubes eps heps M g p initial hall
  have hboundary : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)) := by
    rw [hmeet]
    rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    rcases ht with ht | ht
    · have : t = 0 := ht
      subst t
      exact Or.inl ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · have : t = 1 := ht
      subst t
      exact Or.inr ⟨(q, 1), ⟨mem_univ _, rfl⟩, rfl⟩
  exact nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs
      o A P η κ hA hP hzero hone hboundary (union_comm _ _ ▸ hcover)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Topology

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

theorem exists_spatial_neck_standard_factor_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ M : ConnectedClosedOrientedManifold.{u} 3,
        ∀ g : SmoothRiemannianMetric (𝓡 3) M.Carrier,
          (∀ x : M.Carrier, Nonempty (SpatialNeck g eps x)) → isStandardFactor M := by
  obtain ⟨eta, heta, hprod⟩ := exists_spatial_neck_sphereTwoTimesCircle_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M g hall
  let o : Manifold.SmoothOrientation (𝓡 3) M.Carrier :=
    Manifold.smoothOrientationOfManifoldOrientation (𝓡 3) (by simpa using M.orientation)
  obtain ⟨D⟩ := hprod eps heps M.Carrier g o hall
  exact isStandardFactor_of_diffeomorph_sphereTwoTimesCircle M D

end DifferentialGeometry.Topology
