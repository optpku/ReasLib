/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction.Opens
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Thickening
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealMul
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Lift
public import ReasLib.CategoryTheory.DerivedCategory.Ext

/-!
# Obstructions to lifting maps of modules along first-order thickenings

The connecting class of a map between reductions of modules transports under derived adjunction
to a canonical degree-one obstruction. Its vanishing is equivalent to existence of a lift.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback
  RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModuleMap

variable {X X' : RingedSpace.{u}} {i : X ⟶ X'} [IsFirstOrderThickening i]

end AlgebraicGeometry.RingedSpace.Hom.ModuleMap
