/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LowDegreeHurewiczCubeBridge

noncomputable section

universe u

namespace DifferentialGeometry.Topology

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type u} [TopologicalSpace M]

theorem rfs_homotopy_groups_of_cubeSphereHurewiczCanonical (q : M)
    (hH₂ : Subsingleton (integralSingularHomology 2 M))
    (hcanonTwo : SphereHurewiczTwoCanonical M)
    (hcanonThree : ∀ x : M, Subsingleton (HomotopyGroup (Fin 2) M x) →
      IsSphereHurewiczIsomorphism 2 M x cubeSphereFundamentalClass) :
    Subsingleton (HomotopyGroup (Fin 2) M q) ∧ Function.Bijective (hurewiczThree q) :=
  ⟨homotopyTwo_subsingleton_of_sphereHurewiczTwoCanonical hcanonTwo hH₂ q,
    hurewiczThree_bijective_of_isSphereHurewiczIsomorphism_cubeSphereFundamentalClass q
      (hcanonThree q (homotopyTwo_subsingleton_of_sphereHurewiczTwoCanonical hcanonTwo hH₂ q))⟩

end DifferentialGeometry.Topology
