/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Generic points and the schematic locus of algebraic spaces

On a decent algebraic space the canonical topology on `|X|` is sober, so
irreducible components have generic points. With only finitely many
irreducible components those generic points lie in the schematic locus,
where the local rings are ordinary scheme stalks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace HasFiniteIrreducibleComponents

end HasFiniteIrreducibleComponents

/-- The generic points of irreducible components of `|X|` computed in a given
topology on the points. -/
def genericPointsIn {S : Scheme.{u}} (X : AlgebraicSpace S)
    (τ : TopologicalSpace (Points X)) : Set (Points X) :=
  @genericPoints (Points X) τ

end AlgebraicGeometry.AlgebraicSpace
