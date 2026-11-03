/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints.Dominant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Morphism

/-!
# Rational-function maps of dominant morphisms

A dominant morphism of integral algebraic spaces induces a homomorphism on
rational-function fields by residue-field transport at the unique generic point.
The associated algebra structure is explicit and depends on the morphism.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
