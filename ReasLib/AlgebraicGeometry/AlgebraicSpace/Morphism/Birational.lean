/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints

/-!
# Imports for birational morphisms of algebraic spaces

This module re-exports material on stalks, the schematic locus, and generic points
of algebraic spaces. It also exports the scheme-level definition of birationality,
which requires a bijection on the generic points of irreducible components and
isomorphisms on the corresponding stalks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsBirational

end IsBirational

end AlgebraicGeometry.AlgebraicSpace
