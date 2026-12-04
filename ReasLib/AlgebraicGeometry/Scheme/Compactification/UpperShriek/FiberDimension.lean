/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.FiberDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.LocalDescription
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension

/-!
# Upper shriek and local fiber dimension

This module gathers the affine upper-shriek and projection-formula interfaces, along
with stalks of cohomology sheaves and local dimensions of scheme-theoretic fibers.
The fiber dimension at a source point is the local Krull dimension at the
corresponding point of the fiber.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
