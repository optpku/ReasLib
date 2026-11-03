/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Support

/-!
# Perfect approximation on algebraic spaces

A closed subset `T` of `Points X`, an object `E` of `DerivedQCoh X`, and an integer
`m` form a triple for which approximation holds when a perfect object of `D(𝒪_X)`
supported on `T` maps to `E` by a morphism that is a cohomology isomorphism in every
degree strictly above `m` and an epimorphism in degree `m`.

Perfectness is the library owner `AlgebraicSpace.ModuleDerived.IsPerfect` on `D(𝒪_X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace HasPerfectApproximation

end HasPerfectApproximation

end AlgebraicGeometry.AlgebraicSpace
