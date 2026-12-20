/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Homology.EuclideanSimplexGenerator
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.LocalOrientation

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

theorem localOrientationClass_generator (o : TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) :=
  localOrientationClass_generator_of_euclideanStandardSimplex o x
    DifferentialGeometry.Topology.SimplexDegree.euclideanStandardSimplexClass_generator

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
