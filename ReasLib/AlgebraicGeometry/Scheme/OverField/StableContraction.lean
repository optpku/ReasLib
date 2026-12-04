/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tools for stable contractions of curves

This module re-exports the nodal-curve and arithmetic-genus setup and the
tools for studying proper dualizing complexes and ample modules. It also
exposes higher direct images of module sheaves and categorical zero objects
for formulating cohomological conditions on a contraction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

universe u

@[expose] public section
namespace AlgebraicGeometry

end AlgebraicGeometry
