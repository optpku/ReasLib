/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent

/-!
# Generic points of one-dimensional components

For a scheme `X`, `oneDimensionalGenericPoints X` is the set of generic points of
irreducible components whose associated closed subschemes have topological Krull
dimension one. The dimension condition is imposed on the component containing
the point as its generic point.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

/-- The generic points of the one-dimensional irreducible components of a scheme. -/
noncomputable def oneDimensionalGenericPoints (X : Scheme.{u}) : Set X :=
  {η | ∃ Z : irreducibleComponents X,
    topologicalKrullDim (X.irreducibleComponentSubscheme Z) = 1 ∧
      IsGenericPoint η (Z : Set X)}

end AlgebraicGeometry.Scheme
