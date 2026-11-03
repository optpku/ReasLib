/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder

/-!
# Flat first-order lifts of morphisms of algebraic spaces

A flat lift of a flat morphism `f : X ⟶ Y` across a first-order thickening
`t : Y ⟶ Y'` of algebraic spaces over `S` is a pair `(f' : X' ⟶ Y', a : X ≅ X' ×_{Y'} Y)`
with `f'` flat and `a` over `Y`. The cartesian packaging is an `IsPullback` square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry.AlgebraicSpace DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}

namespace FlatLift

variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

namespace Hom

end Hom

namespace ReduceIdAuto

end ReduceIdAuto

end FlatLift

end AlgebraicGeometry.AlgebraicSpace.Thickening
